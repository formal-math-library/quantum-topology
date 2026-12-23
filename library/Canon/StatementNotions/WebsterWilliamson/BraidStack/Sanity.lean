import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.ParabolicStack
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Tests of the quotient stack of a closed braid

* The points are the elements of the product of the groups of the vertices: an invertible matrix of
  size two for every crossing and a unit for every marked point. An edge acts from the left where it
  ends and from the right where it starts.
* For the unknot with one marked point, the units act on themselves by conjugation. For all trivial
  braids every edge starts and ends at the same marked point, and acts trivially.
* The product of the matrices of all levels changes by conjugation.
* The entry of a crossing vanishes on the upper triangular matrices and is invertible on the big
  Bruhat cell. It can have any value.
* Up to affine bundles this is the quotient of the product of the closures of the Bruhat cells of
  the letters by triangular matrices.
* Every diagram whose strands have labels has a stack. That of an unknot with one marked point is
  `GL i`, acting on itself by conjugation. At a crossing the group is `GL (i + j)`, with block
  diagonal matrices on both sides. For the closure of a braid word, with all labels one, this is the
  stack of the word.
-/

namespace WebsterWilliamson.braidStack.Sanity

open CategoryTheory Matrix Soergel StatementNotions.WebsterWilliamson.Reduction

noncomputable section

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

section Vertex

variable (i : Fin (n - 1))

/-- The strands beside a crossing. -/
abbrev Beside : Type := {q : Fin n // q ≠ lo n i ∧ q ≠ hi n i}

/-- The two strands of a crossing and the strands beside it. -/
def strands : Fin 2 ⊕ Beside i ≃ Fin n :=
  .ofBijective (Sum.elim ![lo n i, hi n i] Subtype.val) <| by
    have h := (lo_lt_hi i).ne
    constructor
    · rintro (a | a) (b | b) hab
      · fin_cases a <;> fin_cases b <;> simp_all [h.symm]
      · fin_cases a
        · exact (b.2.1 hab.symm).elim
        · exact (b.2.2 hab.symm).elim
      · fin_cases b
        · exact (a.2.1 hab).elim
        · exact (a.2.2 hab).elim
      · exact congrArg Sum.inr (Subtype.ext hab)
    · intro q
      by_cases h₀ : q = lo n i
      · exact ⟨.inl 0, h₀.symm⟩
      by_cases h₁ : q = hi n i
      · exact ⟨.inl 1, h₁.symm⟩
      exact ⟨.inr ⟨q, h₀, h₁⟩, rfl⟩

theorem letterBlocks_strands (a : Fin 2 ⊕ Beside i) :
    letterBlocks i (strands i a) = Sum.elim (fun _ ↦ lo n i) Subtype.val a := by
  obtain a | a := a
  · fin_cases a
    · exact if_neg (lo_lt_hi i).ne
    · exact if_pos rfl
  · exact if_neg a.2.2

/-- The block diagonal matrix of a crossing and the marked points beside it. -/
def blockMatrix : Matrix (Fin 2) (Fin 2) A × (Beside i → A) →* Matrix (Fin n) (Fin n) A where
  toFun x := (fromBlocks x.1 0 0 (diagonal x.2)).submatrix (strands i).symm (strands i).symm
  map_one' := by simp
  map_mul' x y := by
    simp [fromBlocks_multiply, submatrix_mul_equiv]
    rfl

theorem blockMatrix_strands (x : Matrix (Fin 2) (Fin 2) A × (Beside i → A)) (a b) :
    blockMatrix i x (strands i a) (strands i b) = fromBlocks x.1 0 0 (diagonal x.2) a b := by
  simp [blockMatrix]

theorem injective_blockMatrix : Function.Injective (blockMatrix (A := A) i) := by
  intro x y h
  have h' (a b) := (blockMatrix_strands i x a b).symm.trans
    (congr($h (strands i a) (strands i b)).trans (blockMatrix_strands i y a b))
  refine Prod.ext (Matrix.ext fun a b ↦ h' (.inl a) (.inl b)) (funext fun q ↦ ?_)
  simpa using h' (.inr q) (.inr q)

theorem exists_blockMatrix_eq_iff (M : Matrix (Fin n) (Fin n) A) :
    (∃ x, blockMatrix i x = M) ↔ ∀ p q, letterBlocks i p ≠ letterBlocks i q → M p q = 0 := by
  rw [← (strands i).forall_congr_right]
  simp_rw [← (strands i).forall_congr_right (q := fun q ↦ letterBlocks i _ ≠ letterBlocks i q → _),
    letterBlocks_strands]
  constructor
  · rintro ⟨x, rfl⟩ (a | a) (b | b) h
    · exact (h rfl).elim
    · rw [blockMatrix_strands]; rfl
    · rw [blockMatrix_strands]; rfl
    · rw [blockMatrix_strands]
      exact diagonal_apply_ne _ fun h' ↦ h (congrArg Subtype.val h')
  · intro h
    refine ⟨(M.submatrix (strands i ∘ .inl) (strands i ∘ .inl), fun q ↦ M q q), Matrix.ext ?_⟩
    rw [← (strands i).forall_congr_right]
    intro a
    rw [← (strands i).forall_congr_right]
    intro b
    rw [blockMatrix_strands]
    obtain a | a := a <;> obtain b | b := b
    · rfl
    · exact (h (.inl a) (.inr b) fun h ↦ b.2.1 h.symm).symm
    · exact (h (.inr a) (.inl b) a.2.1).symm
    · obtain rfl | hab := eq_or_ne a b
      · exact diagonal_apply_eq _ _
      · exact (diagonal_apply_ne _ hab).trans
          (h (.inr a) (.inr b) fun h ↦ hab (Subtype.ext h)).symm

/-- The group of a crossing and of the marked points beside it. -/
abbrev VertexGroup (A : Type) [CommRing A] : Type := GL (Fin 2) A × (Beside i → Aˣ)

/-- An invertible matrix and units are an invertible pair of a matrix and a family. -/
def unitsEquiv : VertexGroup i A ≃* (Matrix (Fin 2) (Fin 2) A × (Beside i → A))ˣ :=
  ((MulEquiv.refl _).prodCongr MulEquiv.piUnits.symm).trans MulEquiv.prodUnits.symm

/-- The invertible matrices at the level of a crossing are the elements of the groups of its
vertices. -/
def vertexEquiv : VertexGroup i A ≃* blockSubgroup (letterBlocks i) A :=
  .ofBijective (((Units.map (blockMatrix i)).comp (unitsEquiv i).toMonoidHom).codRestrict
    (blockSubgroup (letterBlocks i) A) fun _ ↦ (exists_blockMatrix_eq_iff i _).1 ⟨_, rfl⟩) <| by
      refine ⟨fun x y h ↦ (unitsEquiv i).injective (Units.ext (injective_blockMatrix i
        congr(($h).1.1))), fun g ↦ ?_⟩
      obtain ⟨x, hx⟩ := (exists_blockMatrix_eq_iff i g.1.1).2 g.2
      obtain ⟨y, hy⟩ := (exists_blockMatrix_eq_iff i g⁻¹.1.1).2 g⁻¹.2
      obtain ⟨z, hz⟩ := (unitsEquiv i).surjective ⟨x, y, injective_blockMatrix i (by
        rw [map_mul, hx, hy, map_one]
        exact congr(($(mul_inv_cancel g)).1.1)), injective_blockMatrix i (by
        rw [map_mul, hx, hy, map_one]
        exact congr(($(inv_mul_cancel g)).1.1))⟩
      exact ⟨z, Subtype.ext (Units.ext (congr(blockMatrix i ($hz).1).trans hx))⟩

/-- The elements of the groups of the vertices by which the edges on one side act. -/
def edgeElement (t : Fin n → Aˣ) : VertexGroup i A :=
  (Units.map (diagonalRingHom (Fin 2) A).toMonoidHom
    (MulEquiv.piUnits.symm ![t (lo n i), t (hi n i)]), fun q ↦ t q)

theorem vertexEquiv_edgeElement (t : Fin n → Aˣ) :
    vertexEquiv i (edgeElement i t) = blockSubgroup.diagonal (letterBlocks i) t := by
  refine Subtype.ext (Units.ext ((congrArg (submatrix · _ _) (fromBlocks_diagonal _ _)).trans
    ((submatrix_diagonal_equiv _ _).trans (congrArg diagonal ?_))))
  refine ((strands i).comp_symm_eq _ _).2 (funext fun a ↦ ?_)
  obtain a | a := a
  · fin_cases a <;> rfl
  · rfl

/-- The map of the groups of the vertices that a map of rings induces. -/
def mapVertex (f : A →+* B) : VertexGroup i A →* VertexGroup i B :=
  (GeneralLinearGroup.map f).prodMap ((Units.map f.toMonoidHom).compLeft _)

theorem map_vertexEquiv (f : A →+* B) (x : VertexGroup i A) :
    blockSubgroup.map _ f (vertexEquiv i x) = vertexEquiv i (mapVertex i f x) :=
  Subtype.ext (Units.ext (congrArg (submatrix · _ _) ((fromBlocks_map ..).trans
    (fromBlocks_inj.2 ⟨rfl, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f),
      diagonal_map (map_zero f)⟩))))

end Vertex

/-- The invertible diagonal matrices. -/
def diagonalEquiv : (Fin n → Aˣ) ≃* blockSubgroup (n := n) id A :=
  .ofBijective (blockSubgroup.diagonal id) <| by
    refine ⟨fun t u h ↦ funext fun q ↦ Units.ext ?_, fun g ↦ ?_⟩
    · exact (diagonal_apply_eq _ q).symm.trans (congr(($h).1.1 q q).trans (diagonal_apply_eq _ q))
    · exact ⟨fun q ↦ (isUnit_apply_self g q).unit, diagonal_eq_of_forall fun q ↦ rfl⟩

variable {k : Type} [CommRing k] [Algebra k A] {w : List (Fin (n - 1) × Bool)}

/-- The points are the elements of the groups of the vertices. -/
def vertices : (braidStack w k).Points A ≃
    (∀ a : Fin w.length, VertexGroup (w.get a).1 A) × (Fin n → Aˣ) :=
  levelMatricesEquiv.trans (.prodCongr
    (.piCongrRight fun a ↦ (vertexEquiv (w.get a).1).symm.toEquiv) diagonalEquiv.symm.toEquiv)

/-- The element of the group of an edge. The edges at a level are those that end there. -/
def edge (t : (braidStack w k).Group A) (a : Fin (w.length + 1)) (q : Fin n) : Aˣ :=
  (t : Fin (w.length + 1) × Fin n → Aˣ) (a, q)

theorem vertexEquiv_vertices (x : (braidStack w k).Points A) (a : Fin w.length) :
    vertexEquiv (w.get a).1 ((vertices x).1 a) = (levelMatricesEquiv x).1 a :=
  (vertexEquiv _).apply_symm_apply _

theorem diagonalEquiv_vertices (x : (braidStack w k).Points A) :
    diagonalEquiv (vertices x).2 = (levelMatricesEquiv x).2 :=
  diagonalEquiv.apply_symm_apply _

theorem vertices_mapPoint [Algebra k B] (f : A →ₐ[k] B) (x : (braidStack w k).Points A) :
    vertices (QuotientStack.mapPoint f x) = (fun a ↦ mapVertex _ f.toRingHom ((vertices x).1 a),
      fun q ↦ Units.map f.toRingHom.toMonoidHom ((vertices x).2 q)) := by
  refine Prod.ext (funext fun a ↦ (vertexEquiv _).injective ?_) (diagonalEquiv.injective ?_)
  · rw [← map_vertexEquiv, vertexEquiv_vertices, vertexEquiv_vertices]
    rfl
  · exact (diagonalEquiv_vertices _).trans
      (congr(blockSubgroup.map _ _ $(diagonalEquiv_vertices x)).symm.trans
        (blockSubgroup.map_diagonal id f.toRingHom (vertices x).2))

/-- The edges act on both sides of the crossings and of the marked points beside them. -/
theorem vertices_smul_fst (t : (braidStack w k).Group A) (x : (braidStack w k).Points A)
    (a : Fin w.length) : (vertices (t • x)).1 a = edgeElement _ (edge t a.castSucc) *
      (vertices x).1 a * (edgeElement _ (edge t a.succ))⁻¹ := by
  apply (vertexEquiv _).injective
  rw [map_mul, map_mul, map_inv, vertexEquiv_edgeElement, vertexEquiv_edgeElement,
    vertexEquiv_vertices, vertexEquiv_vertices, ← Fin.coeSucc_eq_succ]
  rfl

/-- Where the braid is closed, the edges of the last level end and those of the first one start. -/
theorem vertices_smul_snd (t : (braidStack w k).Group A) (x : (braidStack w k).Points A) :
    (vertices (t • x)).2 = edge t (Fin.last _) * (vertices x).2 * (edge t 0)⁻¹ := by
  apply diagonalEquiv.injective
  rw [map_mul, map_mul, map_inv, diagonalEquiv_vertices, diagonalEquiv_vertices, ← Fin.last_add_one]
  rfl

/-- The edges `a` and `b` that end at a crossing and the edges `c` and `d` that start there take its
matrix `x` to `diag(a, b) x diag(c⁻¹, d⁻¹)`. -/
theorem crossing_smul (t : (braidStack w k).Group A) (x : (braidStack w k).Points A)
    (a : Fin w.length) : ((vertices (t • x)).1 a).1.1 =
      !![(edge t a.castSucc (lo n (w.get a).1)).1, 0; 0, (edge t a.castSucc (hi n (w.get a).1)).1] *
        ((vertices x).1 a).1.1 * !![(edge t a.succ (lo n (w.get a).1))⁻¹.1, 0;
          0, (edge t a.succ (hi n (w.get a).1))⁻¹.1] := by
  have h (u : Fin n → Aˣ) (i : Fin (n - 1)) :
      (edgeElement i u).1.1 = !![(u (lo n i)).1, 0; 0, (u (hi n i)).1] ∧
        (edgeElement i u)⁻¹.1.1 = !![(u (lo n i))⁻¹.1, 0; 0, (u (hi n i))⁻¹.1] := by
    constructor <;> ext p q <;> fin_cases p <;> fin_cases q <;> rfl
  rw [vertices_smul_fst, ← (h _ _).1, ← (h _ _).2]
  rfl

/-- For the unknot with one marked point, the space and the group are the units, which act by
conjugation. -/
theorem exists_unknot_equiv : ∃ (e : (braidStack (n := 1) [] k).Points A ≃ Aˣ)
    (f : (braidStack (n := 1) [] k).Group A ≃* Aˣ), ∀ t x, e (t • x) = f t * e x * (f t)⁻¹ := by
  let e : (braidStack (n := 1) [] k).Points A ≃ Aˣ :=
    vertices.trans ⟨fun x ↦ x.2 0, fun u ↦ (fun a ↦ a.elim0, fun _ ↦ u), fun x ↦ Prod.ext
      (funext fun a ↦ a.elim0) (funext fun q ↦ congrArg x.2 (Subsingleton.elim 0 q)), fun _ ↦ rfl⟩
  let f : (braidStack (n := 1) [] k).Group A ≃* Aˣ :=
    { toFun t := edge t 0 0
      invFun u := fun _ : Fin 1 × Fin 1 ↦ u
      left_inv t := funext fun p : Fin 1 × Fin 1 ↦ congrArg t (Subsingleton.elim (0, 0) p)
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  exact ⟨e, f, fun t x ↦ congrFun (vertices_smul_snd t x) 0⟩

/-- For the trivial braid the edges start and end at the same marked points, and act trivially. -/
theorem smul_eq_of_nil (t : (braidStack ([] : List (Fin (n - 1) × Bool)) k).Group A)
    (x : (braidStack ([] : List (Fin (n - 1) × Bool)) k).Points A) : t • x = x := by
  refine vertices.injective (Prod.ext (funext fun a ↦ a.elim0) ?_)
  rw [vertices_smul_snd]
  exact mul_inv_cancel_comm _ _

/-- The entry of a crossing is the one below the diagonal of its matrix. -/
theorem entry_eq (x : (braidStack w k).Points A) (a : Fin w.length) :
    entry a x = ((vertices x).1 a).1.1 1 0 :=
  congr(($(vertexEquiv_vertices x a)).1.1 (hi n _) (lo n _)).symm.trans
    (blockMatrix_strands (w.get a).1 _ (.inl 1) (.inl 0))

/-- The entries can have any values. -/
theorem exists_entry_eq (c : Fin w.length → A) :
    ∃ x : (braidStack w k).Points A, ∀ a, entry a x = c a := by
  let g (a : Fin w.length) : GL (Fin 2) A :=
    ⟨!![1, 0; c a, 1], !![1, 0; -c a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
  refine ⟨vertices.symm (fun a ↦ (g a, 1), 1), fun a ↦ ?_⟩
  rw [entry_eq, Equiv.apply_symm_apply]
  rfl

/-- The entry of a crossing does not vanish on the big Bruhat cell: the matrices that move the line
of the first basis vector. -/
theorem entry_ne_zero_iff {K : Type} [Field K] [Algebra k K] (x : (braidStack w k).Points K)
    (a : Fin w.length) : entry a x ≠ 0 ↔ Disjoint (K ∙ (Pi.single 0 1 : Fin 2 → K))
      (K ∙ (((vertices x).1 a).1.1 *ᵥ (Pi.single 0 1 : Fin 2 → K))) := by
  set g := ((vertices x).1 a).1 with hg
  have h₀ : g.1 *ᵥ (Pi.single 0 1 : Fin 2 → K) ≠ 0 := fun h ↦ by
    have := mulVec_injective_of_isUnit g.isUnit (h.trans (mulVec_zero _).symm)
    simpa using congrFun this 0
  rw [Submodule.disjoint_span_singleton' h₀, Submodule.mem_span_singleton, entry_eq, ← hg,
    not_iff_not]
  constructor
  · intro h
    refine ⟨g.1 0 0, funext fun p ↦ ?_⟩
    fin_cases p <;> simp [h]
  · rintro ⟨c, hc⟩
    simpa using (congrFun hc 1).symm

/-- The matrix of a level. -/
def matrix (x : (braidStack w k).Points A) (a : Fin (w.length + 1)) : GL (Fin n) A :=
  ((x : LevelMatrices w A) a).1

/-- The entry of a crossing vanishes on the closed Bruhat cell: the upper triangular matrices. -/
theorem entry_eq_zero_iff (x : (braidStack w k).Points A) (a : Fin w.length) :
    entry a x = 0 ↔ (matrix x a.castSucc).1.IsUpperTriangular := by
  refine ⟨fun h p q (hpq : q < p) ↦ ?_, fun h ↦ h (lo_lt_hi _)⟩
  by_cases hb : letterBlocks (w.get a).1 p = letterBlocks (w.get a).1 q
  · obtain rfl | hq := eq_or_ne q (hi n (w.get a).1)
    · rw [letterBlocks_hi, letterBlocks_of_ne _ hpq.ne'] at hb
      exact absurd (hb ▸ hpq) (lo_lt_hi _).not_gt
    rw [letterBlocks_of_ne _ hq] at hb
    obtain rfl | hp := eq_or_ne p (hi n (w.get a).1)
    · rw [← hb, letterBlocks_hi]
      exact h
    · exact absurd (hb.symm.trans (letterBlocks_of_ne _ hp)) hpq.ne
  · exact ((levelMatricesEquiv x).1 a).2 p q hb

/-- The diagonal matrix of the edges that end at a level. -/
def edgeMatrix (t : (braidStack w k).Group A) (a : Fin (w.length + 1)) : GL (Fin n) A :=
  (blockSubgroup.diagonal id (edge t a)).1

theorem matrix_smul (t : (braidStack w k).Group A) (x : (braidStack w k).Points A)
    (a : Fin (w.length + 1)) :
    matrix (t • x) a = edgeMatrix t a * matrix x a * (edgeMatrix t (a + 1))⁻¹ :=
  rfl

theorem prod_ofFn_mul_inv {G : Type*} [Group G] {m : ℕ} (f : Fin m → G) (b : Fin (m + 1) → G) :
    (List.ofFn fun a ↦ b a.castSucc * f a * (b a.succ)⁻¹).prod =
      b 0 * (List.ofFn f).prod * (b (Fin.last m))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have := ih (fun a ↦ f a.succ) fun a ↦ b a.succ
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]
    simp [mul_assoc]

/-- The product of the matrices of all levels changes by conjugation. -/
theorem prod_matrix_smul (t : (braidStack w k).Group A) (x : (braidStack w k).Points A) :
    (List.ofFn (matrix (t • x))).prod =
      edgeMatrix t 0 * (List.ofFn (matrix x)).prod * (edgeMatrix t 0)⁻¹ := by
  let b : Fin (w.length + 2) → GL (Fin n) A := Fin.snoc (edgeMatrix t) (edgeMatrix t 0)
  have h (a : Fin (w.length + 1)) : b a.succ = edgeMatrix t (a + 1) := by
    induction a using Fin.lastCases with
    | last => simp [b]
    | cast a => rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ]; exact Fin.snoc_castSucc ..
  calc (List.ofFn (matrix (t • x))).prod
    _ = (List.ofFn fun a ↦ b a.castSucc * matrix x a * (b a.succ)⁻¹).prod := by
      refine congrArg (fun f ↦ (List.ofFn f).prod) (funext fun a ↦ ?_)
      rw [h, show b a.castSucc = edgeMatrix t a from Fin.snoc_castSucc .., matrix_smul]
    _ = edgeMatrix t 0 * (List.ofFn (matrix x)).prod * (edgeMatrix t 0)⁻¹ := by
      rw [prod_ofFn_mul_inv, show b (Fin.last _) = edgeMatrix t 0 from Fin.snoc_last ..]
      rfl

variable (w k) in
/-- Up to affine bundles the stack is the product of the closures of the Bruhat cells of the letters
and of one copy of the group `B` of the triangular matrices, modulo a copy of `B` at every level. -/
theorem exists_isAffineBundle : ∃ (T : QuotientStack k) (φ : T.Map (parabolicStack w k))
    (ψ : T.Map (braidStack w k)) (ι κ : Type), Finite ι ∧ Finite κ ∧ φ.IsAffineBundle ι ∧
      ψ.IsAffineBundle κ :=
  ⟨_, _, _, _, _, inferInstance, inferInstance,
    isAffineBundle_parabolicTorusStackToParabolicStack w k,
    isAffineBundle_parabolicTorusStackToBraidStack w k⟩

/-! ### Labelled diagrams -/

section Diagram

variable {i j m : ℕ}

/-- The block diagonal matrix of two matrices. -/
def blockHom (e : Fin i ⊕ Fin j ≃ Fin m) :
    Matrix (Fin i) (Fin i) A × Matrix (Fin j) (Fin j) A →* Matrix (Fin m) (Fin m) A where
  toFun x := (fromBlocks x.1 0 0 x.2).submatrix e.symm e.symm
  map_one' := by simp
  map_mul' x y := by simp [fromBlocks_multiply, submatrix_mul_equiv]

/-- The block diagonal invertible matrix of two invertible matrices. -/
def blocks (e : Fin i ⊕ Fin j ≃ Fin m) : GL (Fin i) A × GL (Fin j) A →* GL (Fin m) A :=
  (Units.map (blockHom e)).comp MulEquiv.prodUnits.symm.toMonoidHom

theorem map_blocks (e : Fin i ⊕ Fin j ≃ Fin m) (f : A →+* B) (x : GL (Fin i) A × GL (Fin j) A) :
    GeneralLinearGroup.map f (blocks e x) =
      blocks e (GeneralLinearGroup.map f x.1, GeneralLinearGroup.map f x.2) :=
  Units.ext (congrArg (submatrix · _ _) ((fromBlocks_map ..).trans
    (fromBlocks_inj.2 ⟨rfl, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f), rfl⟩)))

/-- The graph of a labelled diagram: its edges, marked points and crossings with their labels. At a
crossing with the labels `i` and `j` the strand labelled `i` is the upper one before the crossing
and the lower one after it. -/
structure Diagram where
  /-- The edges with a label. -/
  Edge : ℕ → Type
  /-- The marked points on the strands with a label. -/
  Mark : ℕ → Type
  /-- The crossings of strands with two labels. -/
  Crossing : ℕ → ℕ → Type
  /-- The edge that ends at a marked point. -/
  markIn {i : ℕ} : Mark i → Edge i
  /-- The edge that starts at a marked point. -/
  markOut {i : ℕ} : Mark i → Edge i
  /-- The upper edge that ends at a crossing. -/
  upperIn {i j : ℕ} : Crossing i j → Edge i
  /-- The lower edge that ends at a crossing. -/
  lowerIn {i j : ℕ} : Crossing i j → Edge j
  /-- The upper edge that starts at a crossing. -/
  upperOut {i j : ℕ} : Crossing i j → Edge j
  /-- The lower edge that starts at a crossing. -/
  lowerOut {i j : ℕ} : Crossing i j → Edge i

namespace Diagram

variable (D : Diagram)

/-- The product of the groups of the edges. -/
abbrev EdgeGroup (A : Type) [CommRing A] : Type := ∀ i, D.Edge i → GL (Fin i) A

/-- The product of the groups of the vertices. -/
abbrev VertexSpace (A : Type) [CommRing A] : Type :=
  (∀ i, D.Mark i → GL (Fin i) A) × ∀ i j, D.Crossing i j → GL (Fin (i + j)) A

variable {D}

/-- The element of the group of a crossing by which the edges that end there act. -/
def inward (t : D.EdgeGroup A) (c : D.Crossing i j) : GL (Fin (i + j)) A :=
  blocks finSumFinEquiv (t i (D.upperIn c), t j (D.lowerIn c))

/-- The element of the group of a crossing by which the edges that start there act. -/
def outward (t : D.EdgeGroup A) (c : D.Crossing i j) : GL (Fin (i + j)) A :=
  blocks (finSumFinEquiv.trans (finCongr (Nat.add_comm j i)))
    (t j (D.upperOut c), t i (D.lowerOut c))

theorem inward_mul (t u : D.EdgeGroup A) (c : D.Crossing i j) :
    inward (t * u) c = inward t c * inward u c :=
  map_mul (blocks _) (_, _) (_, _)

theorem outward_mul (t u : D.EdgeGroup A) (c : D.Crossing i j) :
    outward (t * u) c = outward t c * outward u c :=
  map_mul (blocks _) (_, _) (_, _)

theorem inward_one (c : D.Crossing i j) : inward (1 : D.EdgeGroup A) c = 1 := map_one (blocks _)

theorem outward_one (c : D.Crossing i j) : outward (1 : D.EdgeGroup A) c = 1 := map_one (blocks _)

variable (D A) in
/-- An edge acts from the left on the vertex where it ends and from the right on the vertex where it
starts. -/
abbrev action : MulAction (D.EdgeGroup A) (D.VertexSpace A) where
  smul t x := (fun i v ↦ t i (D.markIn v) * x.1 i v * (t i (D.markOut v))⁻¹,
    fun i j c ↦ inward t c * x.2 i j c * (outward t c)⁻¹)
  one_smul x := Prod.ext (funext fun i ↦ funext fun v ↦ (by simp : 1 * x.1 i v * 1⁻¹ = _))
    (funext fun i ↦ funext fun j ↦ funext fun c ↦
      (by rw [inward_one, outward_one]; simp :
        inward (1 : D.EdgeGroup A) c * x.2 i j c * (outward (1 : D.EdgeGroup A) c)⁻¹ = _))
  mul_smul t u x := Prod.ext (funext fun i ↦ funext fun v ↦
      (by group : t i (D.markIn v) * u i (D.markIn v) * x.1 i v *
        (t i (D.markOut v) * u i (D.markOut v))⁻¹ = t i (D.markIn v) *
          (u i (D.markIn v) * x.1 i v * (u i (D.markOut v))⁻¹) * (t i (D.markOut v))⁻¹))
    (funext fun i ↦ funext fun j ↦ funext fun c ↦
      (by rw [inward_mul, outward_mul]; group : inward (t * u) c * x.2 i j c *
        (outward (t * u) c)⁻¹ = inward t c * (inward u c * x.2 i j c * (outward u c)⁻¹) *
          (outward t c)⁻¹))

variable (D) (k) in
/-- The quotient stack of a labelled diagram: the product of the groups of the vertices, modulo the
product of the groups of the edges. -/
def stack : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (D.EdgeGroup A)
      map f := GrpCat.ofHom (MonoidHom.pi fun i ↦
        ((GeneralLinearGroup.map f.hom.toRingHom).compLeft _).comp (Pi.evalMonoidHom _ i)) }
    { obj A := D.VertexSpace A
      map f := ↾fun x ↦ (fun i v ↦ GeneralLinearGroup.map f.hom.toRingHom (x.1 i v),
        fun i j c ↦ GeneralLinearGroup.map f.hom.toRingHom (x.2 i j c)) }
    (fun A ↦ D.action A)
    (fun {A B} f t x ↦ by
      let φ (m : ℕ) := GeneralLinearGroup.map (n := Fin m) f.hom.toRingHom
      let t' : D.EdgeGroup A := t
      let x' : D.VertexSpace A := x
      refine Prod.ext (funext fun i ↦ funext fun v ↦ ?_)
        (funext fun i ↦ funext fun j ↦ funext fun c ↦ ?_)
      · change φ i (t' i (D.markIn v) * x'.1 i v * (t' i (D.markOut v))⁻¹) = _
        rw [map_mul, map_mul, map_inv]
        rfl
      · change φ (i + j) (inward t' c * x'.2 i j c * (outward t' c)⁻¹) = _
        rw [map_mul, map_mul, map_inv, inward, outward]
        simp only [φ, map_blocks]
        rfl)

end Diagram

/-- The standard diagram of the unknot labelled `i`, with one marked point. -/
def unknot (i : ℕ) : Diagram where
  Edge m := PLift (m = i)
  Mark m := PLift (m = i)
  Crossing _ _ := Empty
  markIn := id
  markOut := id
  upperIn := nofun
  lowerIn := nofun
  upperOut := nofun
  lowerOut := nofun

/-- The unknot labelled `i` with one marked point gives the group `GL i`, acting on itself by
conjugation. -/
theorem exists_unknot_mulEquiv (i : ℕ) : ∃ (e : ((unknot i).stack k).Group A ≃* GL (Fin i) A)
    (p : ((unknot i).stack k).Points A ≃ GL (Fin i) A), ∀ t x, p (t • x) = e t * p x * (e t)⁻¹ := by
  let e : (∀ m, PLift (m = i) → GL (Fin m) A) ≃ GL (Fin i) A :=
    { toFun t := t i ⟨rfl⟩
      invFun g m h := h.down ▸ g
      left_inv t := funext fun m ↦ funext fun ⟨h⟩ ↦ by subst h; rfl
      right_inv g := rfl }
  let p : (unknot i).VertexSpace A ≃ GL (Fin i) A :=
    { toFun x := e x.1
      invFun g := (e.symm g, fun _ _ c ↦ c.elim)
      left_inv x := Prod.ext (e.symm_apply_apply _) (funext fun _ ↦ funext fun _ ↦ funext nofun)
      right_inv g := e.apply_symm_apply g }
  exact ⟨⟨e, fun _ _ ↦ rfl⟩, p, fun _ _ ↦ rfl⟩

/-- A crossing of strands labelled `i` and `j`. -/
def crossing (i j : ℕ) : Diagram where
  Edge m := (PLift (m = i) ⊕ PLift (m = j)) ⊕ PLift (m = j) ⊕ PLift (m = i)
  Mark _ := Empty
  Crossing a b := PLift (a = i ∧ b = j)
  markIn := nofun
  markOut := nofun
  upperIn c := .inl (.inl ⟨c.down.1⟩)
  lowerIn c := .inl (.inr ⟨c.down.2⟩)
  upperOut c := .inr (.inl ⟨c.down.2⟩)
  lowerOut c := .inr (.inr ⟨c.down.1⟩)

/-- A crossing gives the group `GL (i + j)`, on which two block diagonal matrices act from the left
and from the right. -/
theorem exists_crossing_equiv (i j : ℕ) : ∃ (e : ((crossing i j).stack k).Group A ≃*
      (GL (Fin i) A × GL (Fin j) A) × GL (Fin j) A × GL (Fin i) A)
    (p : ((crossing i j).stack k).Points A ≃ GL (Fin (i + j)) A), ∀ t x, p (t • x) =
      blocks finSumFinEquiv (e t).1 * p x *
        (blocks (finSumFinEquiv.trans (finCongr (Nat.add_comm j i))) (e t).2)⁻¹ := by
  let e : (crossing i j).EdgeGroup A ≃
      (GL (Fin i) A × GL (Fin j) A) × GL (Fin j) A × GL (Fin i) A :=
    { toFun t := ((t i (.inl (.inl ⟨rfl⟩)), t j (.inl (.inr ⟨rfl⟩))),
        t j (.inr (.inl ⟨rfl⟩)), t i (.inr (.inr ⟨rfl⟩)))
      invFun g m := Sum.elim (Sum.elim (fun h ↦ h.down ▸ g.1.1) fun h ↦ h.down ▸ g.1.2)
        (Sum.elim (fun h ↦ h.down ▸ g.2.1) fun h ↦ h.down ▸ g.2.2)
      left_inv t := funext fun m ↦ funext fun h ↦ by
        obtain (h | h) | h | h := h <;> cases h with | up h => subst h; rfl
      right_inv g := rfl }
  let p : (crossing i j).VertexSpace A ≃ GL (Fin (i + j)) A :=
    { toFun x := x.2 i j ⟨rfl, rfl⟩
      invFun g := (fun _ c ↦ c.elim, fun a b h ↦ h.down.1 ▸ h.down.2 ▸ g)
      left_inv x := Prod.ext (funext fun _ ↦ funext nofun)
        (funext fun a ↦ funext fun b ↦ funext fun ⟨h, h'⟩ ↦ by subst h h'; rfl)
      right_inv g := rfl }
  exact ⟨⟨e, fun _ _ ↦ rfl⟩, p, fun _ _ ↦ rfl⟩

/-- The closure of a braid word, with all labels one. -/
def closure (w : List (Fin (n - 1) × Bool)) : Diagram where
  Edge m := {_q : Fin (w.length + 1) × Fin n // m = 1}
  Mark m := {_q : (Σ a : Fin w.length, Beside (w.get a).1) ⊕ Fin n // m = 1}
  Crossing i j := {_a : Fin w.length // i = 1 ∧ j = 1}
  markIn q := ⟨Sum.elim (fun q ↦ (q.1.castSucc, q.2.1)) (fun q ↦ (Fin.last _, q)) q.1, q.2⟩
  markOut q := ⟨Sum.elim (fun q ↦ (q.1.succ, q.2.1)) (fun q ↦ (0, q)) q.1, q.2⟩
  upperIn a := ⟨(a.1.castSucc, lo n (w.get a.1).1), a.2.1⟩
  lowerIn a := ⟨(a.1.castSucc, hi n (w.get a.1).1), a.2.2⟩
  upperOut a := ⟨(a.1.succ, lo n (w.get a.1).1), a.2.2⟩
  lowerOut a := ⟨(a.1.succ, hi n (w.get a.1).1), a.2.1⟩

/-- The invertible matrices of size one are the units. -/
def unitEquiv : GL (Fin 1) A ≃* Aˣ := Units.mapEquiv uniqueRingEquiv.toMulEquiv

theorem unitEquiv_mul_mul_inv (g x h : GL (Fin 1) A) :
    unitEquiv (g * x * h⁻¹) = unitEquiv g * unitEquiv x * (unitEquiv h)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

/-- The edges of the closure of a braid word are those of its levels. -/
def closureEdge : (closure w).EdgeGroup A →* (Fin (w.length + 1) × Fin n → Aˣ) where
  toFun t q := unitEquiv (t 1 ⟨q, rfl⟩)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

theorem blocks_one (e : Fin 1 ⊕ Fin 1 ≃ Fin 2) (he : e (.inl 0) = 0) (g h : GL (Fin 1) A) :
    blocks e (g, h) = Units.map (diagonalRingHom (Fin 2) A).toMonoidHom
      (MulEquiv.piUnits.symm ![unitEquiv g, unitEquiv h]) := by
  have he' : e (.inr 0) = 1 := by
    have h₁ : e (.inr 0) ≠ 0 := fun h ↦ Sum.inr_ne_inl (e.injective (h.trans he.symm))
    generalize e (.inr 0) = p at h₁
    fin_cases p <;> simp_all
  refine Units.ext (Matrix.ext ?_)
  have key (a b : Fin 1 ⊕ Fin 1) : (blocks e (g, h)).1 (e a) (e b) =
      fromBlocks g.1 0 0 h.1 a b := by
    simp [blocks, blockHom]
    rfl
  intro p q
  obtain ⟨p, rfl⟩ := e.surjective p
  obtain ⟨q, rfl⟩ := e.surjective q
  rw [key]
  obtain p | p := p <;> obtain q | q := q <;> obtain rfl := Subsingleton.elim p 0 <;>
    obtain rfl := Subsingleton.elim q 0 <;> simp only [he, he'] <;> rfl

/-- The stack of a braid word is that of the diagram of its closure. -/
def closureMap (w : List (Fin (n - 1) × Bool)) : ((closure w).stack k).Map (braidStack w k) where
  onGroup _ _ _ := closureEdge
  onPoints {A} _ _ x := (vertices (k := k)).symm
    (fun a ↦ ((x : (closure w).VertexSpace A).2 1 1 ⟨a, rfl, rfl⟩,
      fun q ↦ unitEquiv ((x : (closure w).VertexSpace A).1 1 ⟨.inl ⟨a, q⟩, rfl⟩)),
        fun q ↦ unitEquiv ((x : (closure w).VertexSpace A).1 1 ⟨.inr q, rfl⟩))
  onGroup_mapGroup f g := funext fun q ↦ Units.ext rfl
  onPoints_mapPoint f x := by
    refine vertices.injective ?_
    rw [vertices_mapPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Prod.ext (funext fun a ↦ Prod.ext rfl (funext fun q ↦ Units.ext rfl))
      (funext fun q ↦ Units.ext rfl)
  onPoints_smul t x := by
    refine vertices.injective (Prod.ext (funext fun a ↦ ?_) ?_)
    · rw [vertices_smul_fst, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine Prod.ext ?_ (funext fun q ↦ ?_)
      · exact congr($(blocks_one _ rfl _ _) * _ * ($(blocks_one _ rfl _ _))⁻¹)
      · exact unitEquiv_mul_mul_inv ..
    · rw [vertices_smul_snd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact funext fun q ↦ unitEquiv_mul_mul_inv ..

/-- This map is an isomorphism. -/
theorem bijective_closureMap (w : List (Fin (n - 1) × Bool)) :
    Function.Bijective ((closureMap (k := k) w).onGroup A) ∧
      Function.Bijective ((closureMap (k := k) w).onPoints (A := A)) := by
  refine ⟨⟨fun t u h ↦ ?_, fun t ↦ ?_⟩, vertices.symm.bijective.comp ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩⟩
  · refine funext fun m ↦ funext fun ⟨q, hm⟩ ↦ ?_
    subst hm
    exact unitEquiv.injective (congrFun h q)
  · exact ⟨fun m q ↦ q.2 ▸ unitEquiv.symm ((t : Fin (w.length + 1) × Fin n → Aˣ) q.1),
      funext fun q ↦ unitEquiv.apply_symm_apply _⟩
  · refine Prod.ext (funext fun m ↦ funext fun ⟨q, hm⟩ ↦ ?_)
      (funext fun i ↦ funext fun j ↦ funext fun ⟨a, hi, hj⟩ ↦ ?_)
    · subst hm
      obtain ⟨a, q⟩ | q := q
      · exact unitEquiv.injective congr(($h).1 a |>.2 q)
      · exact unitEquiv.injective congr(($h).2 q)
    · subst hi hj
      exact congr(($h).1 a |>.1)
  · exact ⟨(fun m q ↦ q.2 ▸ unitEquiv.symm (Sum.elim (fun q ↦ (x.1 q.1).2 q.2) x.2 q.1),
      fun i j a ↦ cast (congrArg₂ (fun i j ↦ GL (Fin (i + j)) A) a.2.1.symm a.2.2.symm)
        (x.1 a.1).1),
      Prod.ext (funext fun a ↦ Prod.ext rfl (funext fun q ↦ unitEquiv.apply_symm_apply _))
        (funext fun q ↦ unitEquiv.apply_symm_apply _)⟩

end Diagram

end

end WebsterWilliamson.braidStack.Sanity
