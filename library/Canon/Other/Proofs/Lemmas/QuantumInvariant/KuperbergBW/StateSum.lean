import Canon.Other.Proofs.Lemmas.Algebra.CyclicProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Entries
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence

/-!
# The state sum of an involutory Hopf algebra as a Kuperberg contraction

For the modules over an involutory Hopf algebra of invertible dimension `K` the state sum of
Barrett and Westbury of a triangulation with `v` vertices and `F` triangles is `K^(-v-F)` times the
contraction with an upper circle for each edge, reading the wires of the edge, and a lower circle
for each triangle, reading its sides opposite the vertices `0`, `2`, `1` with signs `+ + -`.

Route: each tetrahedron is a sum over indices at its edges, each triangle an average over the
integral, so the invariant of a labelling is a sum over crossings of traces in the dual algebra
times products of matrices around the edges; summing the labels gives regular traces.
-/

open CategoryTheory MonoidalCategory Module
open scoped TensorProduct

namespace Canon.Kuperberg

noncomputable section

universe u v t i

open InvolutoryHopf

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (l : T.Simplex 1 → FinDimModule k A)

/-- The indices at the six edges of a tetrahedron, sorted by the edges. -/
abbrev LocalIndex (τ : T.Simplex 3) : Type t :=
  ∀ e, {m : Fin 6 // tetrahedronEdge τ m = e} → Fin (finrank k (l e))

/-- The indices at all edges of all tetrahedra, sorted by the edges. -/
abbrev GlobalIndex : Type t :=
  ∀ e, {x : T.Simplex 3 × Fin 6 // tetrahedronEdge x.1 x.2 = e} → Fin (finrank k (l e))

/-- A family of indices at all edges of all tetrahedra is one family for each tetrahedron. -/
def globalIndexEquiv : GlobalIndex T l ≃ ∀ τ, LocalIndex T l τ where
  toFun i τ e m := i e ⟨(τ, m.1), m.2⟩
  invFun L e x := L x.1.1 e ⟨x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The indices at six edges, one by one. -/
def localIndexEquiv (τ : T.Simplex 3) : LocalIndex T l τ ≃
    Fin (finrank k (l (tetrahedronEdge τ 0))) × Fin (finrank k (l (tetrahedronEdge τ 1))) ×
    Fin (finrank k (l (tetrahedronEdge τ 2))) × Fin (finrank k (l (tetrahedronEdge τ 3))) ×
    Fin (finrank k (l (tetrahedronEdge τ 4))) × Fin (finrank k (l (tetrahedronEdge τ 5))) where
  toFun L := (L _ ⟨0, rfl⟩, L _ ⟨1, rfl⟩, L _ ⟨2, rfl⟩, L _ ⟨3, rfl⟩, L _ ⟨4, rfl⟩, L _ ⟨5, rfl⟩)
  invFun a e x := x.2 ▸
    (match x.1 with
      | 0 => a.1
      | 1 => a.2.1
      | 2 => a.2.2.1
      | 3 => a.2.2.2.1
      | 4 => a.2.2.2.2.1
      | 5 => a.2.2.2.2.2)
  left_inv L := funext fun e => funext fun ⟨m, hm⟩ => by
    subst hm
    fin_cases m <;> rfl
  right_inv _ := rfl

/-- The entry of a state of a triangle at indices on its sides. -/
def sideStateEntry (s : T.Simplex 2) (J : ∀ m, Fin (finrank k (l (triangleSide (s, m)))))
    (x : StateSum.faceSpace T l s) : k :=
  stateEntry (Module.finBasis k (l (triangleSide (s, 0)))) (Module.finBasis k
      (l (triangleSide (s, 1))))
    (Module.finBasis k (l (triangleSide (s, 2)))) (J 0) (J 1) (J 2) x

/-- The entry of a dual state of a triangle at indices on its sides. -/
def sideDualEntry (s : T.Simplex 2) (J : ∀ m, Fin (finrank k (l (triangleSide (s, m)))))
    (y : StateSum.dualFaceSpace T l s) : k :=
  dualEntry (Module.finBasis k (l (triangleSide (s, 0)))) (Module.finBasis k
      (l (triangleSide (s, 1))))
    (Module.finBasis k (l (triangleSide (s, 2)))) (J 0) (J 1) (J 2) y

/-- The indices on the sides of a face of a tetrahedron. -/
def faceIndex (i : GlobalIndex T l) (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2)
    (h : q.1.face q.2 = s) (m : Fin 3) : Fin (finrank k (l (triangleSide (s, m)))) :=
  i _ ⟨(q.1, faceSide q.2 m), h ▸ (triangleSide_face q.1 q.2 m).symm⟩

/-- The entry of the state or dual state on a face of a tetrahedron. -/
def faceTerm (x : ∀ s, StateSum.faceSpace T l s) (y : ∀ s, StateSum.dualFaceSpace T l s)
    (i : GlobalIndex T l) (q : T.Simplex 3 × Fin 4) : k :=
  if T.inducedSign q = -1 then
    sideStateEntry T l (q.1.face q.2) (faceIndex T l i q _ rfl) (x (q.1.face q.2))
  else sideDualEntry T l (q.1.face q.2) (faceIndex T l i q _ rfl) (y (q.1.face q.2))

/-- The faces of one induced sign are the triangles. -/
def cofaceEquiv (ε : ℤˣ) : T.Simplex 2 ≃ {q : T.Simplex 3 × Fin 4 // T.inducedSign q = ε} where
  toFun s := ⟨coface T s ε, inducedSign_coface T s ε⟩
  invFun q := q.1.1.face q.1.2
  left_inv s := coface_face T s ε
  right_inv q := Subtype.ext (eq_coface T rfl q.2).symm

theorem prod_faceTerm (x : ∀ s, StateSum.faceSpace T l s) (y : ∀ s, StateSum.dualFaceSpace T l s)
    (i : GlobalIndex T l) :
    ∏ q, faceTerm T l x y i q = ∏ s,
      sideStateEntry T l s (faceIndex T l i _ s (coface_face T s (-1))) (x s) *
        sideDualEntry T l s (faceIndex T l i _ s (coface_face T s 1)) (y s) := by
  classical
  have hS : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2) (h : q.1.face q.2 = s),
      T.inducedSign q = -1 →
      faceTerm T l x y i q = sideStateEntry T l s (faceIndex T l i q s h) (x s) := by
    intro q s h hε
    subst h
    rw [faceTerm, if_pos hε]
  have hD : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2) (h : q.1.face q.2 = s),
      T.inducedSign q = 1 →
      faceTerm T l x y i q = sideDualEntry T l s (faceIndex T l i q s h) (y s) := by
    intro q s h hε
    subst h
    rw [faceTerm, if_neg (by rw [hε]; decide)]
  rw [Finset.prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype
    (fun q => T.inducedSign q = -1)]
  congr 1
  · rw [← (cofaceEquiv T (-1)).prod_comp]
    exact Finset.prod_congr rfl fun s _ => hS _ s (coface_face T s _) (inducedSign_coface T s _)
  · rw [← ((cofaceEquiv T 1).trans (Equiv.subtypeEquivRight fun q => by
      rcases Int.units_eq_one_or (T.inducedSign q) with h | h <;> simp [h])).prod_comp]
    exact Finset.prod_congr rfl fun s _ => hD _ s (coface_face T s _) (inducedSign_coface T s _)

/-- Around an edge the sum over the indices of the products of matrices at the crossings is the
trace of the product along a list of its crossings which follows the wire. -/
theorem sum_prod_wire_eq_trace (e : T.Simplex 1) (W : List (T.Simplex 2 × Fin 3)) (hnd : W.Nodup)
    (hmem : ∀ p, p ∈ W ↔ triangleSide p = e)
    (hstep : ∀ p ∈ W, IsWireStep T p (W.formPerm p)) (x : T.Simplex 2 × Fin 3 → A) :
    ∑ ie : {y : T.Simplex 3 × Fin 6 // tetrahedronEdge y.1 y.2 = e} → Fin (finrank k (l e)),
      ∏ p : {p // triangleSide p = e},
        LinearMap.toMatrix (Module.finBasis k (l e)) (Module.finBasis k (l e))
          ((l e).action (x p.1))
          (ie ⟨wireTail T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩)
          (ie ⟨wireHead T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩) =
      LinearMap.trace k (l e) ((l e).action (W.map x).prod) := by
  classical
  let M := fun p => LinearMap.toMatrix (Module.finBasis k (l e)) (Module.finBasis k (l e))
    ((l e).action (x p))
  let tail : {p // triangleSide p = e} → {y : T.Simplex 3 × Fin 6 // tetrahedronEdge y.1 y.2 = e} :=
    fun p => ⟨wireTail T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩
  let head : {p // triangleSide p = e} → {y : T.Simplex 3 × Fin 6 // tetrahedronEdge y.1 y.2 = e} :=
    fun p => ⟨wireHead T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩
  let L : List {p // triangleSide p = e} := W.attach.map fun p => ⟨p.1, (hmem p.1).1 p.2⟩
  have hL : L.map Subtype.val = W := by
    rw [List.map_map]
    exact W.attach_map_subtype_val
  have hLnd : L.Nodup := List.Nodup.of_map Subtype.val (hL.symm ▸ hnd)
  have hLmem : ∀ p, p ∈ L := fun p =>
    List.mem_map.2 ⟨⟨p.1, (hmem p.1).2 p.2⟩, List.mem_attach _ _, rfl⟩
  have hLne : L ≠ [] := fun h => by
    obtain ⟨p, hp⟩ := exists_triangleSide_eq T e
    exact List.not_mem_nil (h ▸ hLmem ⟨p, hp⟩)
  have hperm : ∀ p, head p = tail (L.formPerm p) := fun p => by
    refine Subtype.ext ?_
    have hv : W.formPerm p.1 = (L.formPerm p).1 := by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (hLmem p)
      have hn' : n < W.length := by rw [← hL, List.length_map]; exact hn
      rw [List.formPerm_apply_getElem L hLnd n hn,
        show (L[n]).1 = W[n] by simp [L],
        List.formPerm_apply_getElem _ (hnd) n hn']
      simp [L]
    show wireHead T p.1 = wireTail T (L.formPerm p).1
    rw [← hv]
    exact wireHead_eq_wireTail T (hstep p.1 ((hmem p.1).2 p.2))
  have htail : Function.Bijective tail := by
    refine ⟨fun p q h => Subtype.ext ((wireTail_bijective T).1 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := (wireTail_bijective T).2 x
    exact ⟨⟨p, (tetrahedronEdge_coface T p _).symm.trans hx⟩, rfl⟩
  rw [← (Equiv.arrowCongr (Equiv.ofBijective _ htail) (Equiv.refl _)).sum_comp
    (fun ie : _ → Fin (finrank k (l e)) => ∏ p, M p.1 (ie (tail p)) (ie (head p)))]
  refine (Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun p _ => ?_).trans
    ((sum_prod_formPerm_eq_trace L hLnd hLmem hLne fun p => M p.1).trans ?_)
  · rw [hperm p]
    simp [Equiv.ofBijective_symm_apply_apply]
  · rw [show L.map (fun p => M p.1) = W.map M from
      (List.map_map (g := M) (f := Subtype.val) (l := L)).symm.trans (congrArg (List.map M) hL),
      LinearMap.trace_eq_matrix_trace k (Module.finBasis k (l e))]
    refine congrArg Matrix.trace ?_
    refine ((map_list_prod ((LinearMap.toMatrixAlgEquiv
      (Module.finBasis k (l e))).toAlgHom.comp (l e).action) (W.map x)).trans ?_).symm
    rw [List.map_map]
    rfl

variable [IsInvolutoryHopf k A] [FiniteDimensional k A] [NeZero (Module.finrank k A : k)]
  (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X)

include hEnd

-- The sides of the four faces are compared with the six edges by definitional unfolding.
set_option maxHeartbeats 400000 in
/-- The value of a tetrahedron as a sum over the indices at its edges. -/
theorem tetrahedronValue_eq_sum (x : ∀ s, StateSum.faceSpace T l s)
    (y : ∀ s, StateSum.dualFaceSpace T l s) (τ : T.Simplex 3) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.tetrahedronValue k T l x y τ = ∑ L : LocalIndex T l τ, ∏ f : Fin 4,
      if T.inducedSign (τ, f) = -1 then
        sideStateEntry T l (τ.face f)
          (fun m => L _ ⟨faceSide f m, (triangleSide_face τ f m).symm⟩) (x (τ.face f))
      else sideDualEntry T l (τ.face f)
          (fun m => L _ ⟨faceSide f m, (triangleSide_face τ f m).symm⟩) (y (τ.face f)) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  let B := fun m => Module.finBasis k (l (tetrahedronEdge τ m))
  rw [← (localIndexEquiv T l τ).symm.sum_comp, StateSum.tetrahedronValue]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_four]
  rcases Int.units_eq_one_or (T.sign τ) with h | h
  · rw [if_pos h]
    refine Eq.trans (tetrahedronPos_eq_sum hEnd (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) _ _ _ _) ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [if_neg (by simp [OrientedSingularManifold.inducedSign, h]),
      if_pos (by simp [OrientedSingularManifold.inducedSign, h]),
      if_neg (by simp [OrientedSingularManifold.inducedSign, h]),
      if_pos (by simp [OrientedSingularManifold.inducedSign, h]; decide)]
    change _ = dualEntry (B 3) (B 4) (B 2) d e c _ * stateEntry (B 3) (B 5) (B 1) d f b _ *
      dualEntry (B 4) (B 5) (B 0) e f a _ * stateEntry (B 2) (B 1) (B 0) c b a _
    ring
  · rw [if_neg (by rw [h]; decide)]
    refine Eq.trans (tetrahedronNeg_eq_sum hEnd (B 0) (B 1) (B 2) (B 3) (B 4) (B 5) _ _ _ _) ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [if_pos (by simp [OrientedSingularManifold.inducedSign, h]),
      if_neg (by simp [OrientedSingularManifold.inducedSign, h]),
      if_pos (by simp [OrientedSingularManifold.inducedSign, h]),
      if_neg (by simp [OrientedSingularManifold.inducedSign, h]; decide)]
    change _ = stateEntry (B 3) (B 4) (B 2) d e c _ * dualEntry (B 3) (B 5) (B 1) d f b _ *
      stateEntry (B 4) (B 5) (B 0) e f a _ * dualEntry (B 2) (B 1) (B 0) c b a _
    ring

/-- The invariant of a labelling as a sum over the indices of products over the triangles. -/
theorem simplicialInvariant_eq_sum_index :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.simplicialInvariant k T l = ∑ i : GlobalIndex T l, ∏ s : T.Simplex 2,
      ∑ j, sideStateEntry T l s (faceIndex T l i _ s (coface_face T s (-1)))
          (Module.finBasis k (StateSum.faceSpace T l s) j) *
        sideDualEntry T l s (faceIndex T l i _ s (coface_face T s 1))
          (StateSum.traceDual (Module.finBasis k (StateSum.faceSpace T l s)) j) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  simp only [Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tetrahedronValue_eq_sum T l hEnd, Fintype.prod_sum]
  rw [← (globalIndexEquiv T l).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (prod_faceTerm T l _ _ i)
  rw [Fintype.prod_prod_type]
  rfl

/-- The matrix which a crossing carries: the action, on the module of its side, of a basis element
of the algebra, through the antipode on a middle side. -/
def crossingMatrix {κ : Type*} [Fintype κ] (bA : Basis κ k A) (p : T.Simplex 2 × Fin 3) (i : κ) :
    Matrix (Fin (finrank k (l (triangleSide p)))) (Fin (finrank k (l (triangleSide p)))) k :=
  LinearMap.toMatrix (Module.finBasis k (l (triangleSide p)))
    (Module.finBasis k (l (triangleSide p)))
    ((l (triangleSide p)).action (signedElement k A (decide (p.2 ≠ 1)) (bA i)))

/-- The trace in the dual algebra that a triangle carries. -/
def triangleTrace {κ : Type*} [Fintype κ] (bA : Basis κ k A) (g : Fin 3 → κ) : k :=
  regularTrace k (DualHopf k A) (DualHopf.toDual.symm (bA.coord (g 0)) *
    DualHopf.toDual.symm (bA.coord (g 2)) * DualHopf.toDual.symm (bA.coord (g 1)))

include hEnd

/-- The invariant of a labelling: for each assignment of basis elements to the crossings, traces
in the dual algebra for the triangles times traces of the products of the actions around the
edges. -/
theorem simplicialInvariant_eq_sum_crossings {κ : Type*} [Fintype κ] (bA : Basis κ k A)
    (W : T.Simplex 1 → List (T.Simplex 2 × Fin 3)) (hnd : ∀ e, (W e).Nodup)
    (hmem : ∀ e p, p ∈ W e ↔ triangleSide p = e)
    (hstep : ∀ e, ∀ p ∈ W e, IsWireStep T p ((W e).formPerm p)) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.simplicialInvariant k T l =
      (finrank k A : k)⁻¹ ^ Fintype.card (T.Simplex 2) * ∑ f : T.Simplex 2 × Fin 3 → κ,
        (∏ s, triangleTrace bA fun m => f (s, m)) * ∏ e, LinearMap.trace k (l e)
          ((l e).action ((W e).map fun p =>
            signedElement k A (decide (p.2 ≠ 1)) (bA (f p))).prod) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  have hcas : ∀ (i : GlobalIndex T l) (s : T.Simplex 2),
      (∑ j, sideStateEntry T l s (faceIndex T l i _ s (coface_face T s (-1)))
          (Module.finBasis k (StateSum.faceSpace T l s) j) *
        sideDualEntry T l s (faceIndex T l i _ s (coface_face T s 1))
          (StateSum.traceDual (Module.finBasis k (StateSum.faceSpace T l s)) j)) =
      (finrank k A : k)⁻¹ * ∑ g : Fin 3 → κ, triangleTrace bA g *
        ∏ m, crossingMatrix T l bA (s, m) (g m)
          (i _ ⟨wireTail T (s, m), tetrahedronEdge_coface T (s, m) _⟩)
          (i _ ⟨wireHead T (s, m), tetrahedronEdge_coface T (s, m) _⟩) := by
    intro i s
    refine Eq.trans (sum_stateEntry_mul_dualEntry hEnd bA _ _ _ _ _ _ _ _ _) ?_
    refine congrArg ((finrank k A : k)⁻¹ * ·) ?_
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun x => ![x.1, x.2.2, x.2.1]
        invFun := fun g => (g 0, g 2, g 1)
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun m => by fin_cases m <;> rfl } _ _ fun x => ?_
    rw [Fin.prod_univ_three]
    exact (congrArg (_ * ·) (mul_right_comm _ _ _)).trans rfl
  rw [simplicialInvariant_eq_sum_index T l hEnd]
  simp only [hcas, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum,
    ← Finset.mul_sum]
  refine congrArg ((finrank k A : k)⁻¹ ^ Fintype.card (T.Simplex 2) * ·) ?_
  rw [Finset.sum_comm, ← (Equiv.curry (T.Simplex 2) (Fin 3) κ).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg ((∏ s, triangleTrace bA fun m => f (s, m)) * ·) ?_
  let M : ∀ (e : T.Simplex 1) (p : T.Simplex 2 × Fin 3),
      Matrix (Fin (finrank k (l e))) (Fin (finrank k (l e))) k :=
    fun e p => LinearMap.toMatrix (Module.finBasis k (l e)) (Module.finBasis k (l e))
      ((l e).action (signedElement k A (decide (p.2 ≠ 1)) (bA (f p))))
  let tail : ∀ e, {p // triangleSide p = e} →
      {x : T.Simplex 3 × Fin 6 // tetrahedronEdge x.1 x.2 = e} :=
    fun e p => ⟨wireTail T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩
  let head : ∀ e, {p // triangleSide p = e} →
      {x : T.Simplex 3 × Fin 6 // tetrahedronEdge x.1 x.2 = e} :=
    fun e p => ⟨wireHead T p.1, (tetrahedronEdge_coface T p.1 _).trans p.2⟩
  have hterm : ∀ (i : GlobalIndex T l) (e : T.Simplex 1) (p : {p // triangleSide p = e}),
      crossingMatrix T l bA p.1 (f p.1)
          (i _ ⟨wireTail T p.1, tetrahedronEdge_coface T p.1 _⟩)
          (i _ ⟨wireHead T p.1, tetrahedronEdge_coface T p.1 _⟩) =
        M e p.1 (i e (tail e p)) (i e (head e p)) := by
    rintro i e ⟨p, h⟩
    subst h
    rfl
  calc ∑ i : GlobalIndex T l, ∏ s, ∏ m, crossingMatrix T l bA (s, m) (f (s, m))
          (i _ ⟨wireTail T (s, m), tetrahedronEdge_coface T (s, m) _⟩)
          (i _ ⟨wireHead T (s, m), tetrahedronEdge_coface T (s, m) _⟩)
      = ∑ i : GlobalIndex T l, ∏ e, ∏ p, M e p.1 (i e (tail e p)) (i e (head e p)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [← Fintype.prod_prod_type fun p : T.Simplex 2 × Fin 3 => crossingMatrix T l bA p (f p)
            (i _ ⟨wireTail T p, tetrahedronEdge_coface T p _⟩)
            (i _ ⟨wireHead T p, tetrahedronEdge_coface T p _⟩),
            ← Fintype.prod_fiberwise triangleSide]
          exact Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun p _ => hterm i e p
    _ = ∏ e, ∑ ie : _ → Fin (finrank k (l e)), ∏ p, M e p.1 (ie (tail e p)) (ie (head e p)) := by
        rw [Fintype.prod_sum]
    _ = _ := Finset.prod_congr rfl fun e _ => by
        rw [← sum_prod_wire_eq_trace T l e (W e) (hnd e) (hmem e) (hstep e)
          fun p => signedElement k A (decide (p.2 ≠ 1)) (bA (f p))]

omit l in
/-- The state sum of the modules over an involutory Hopf algebra is the contraction of the circles
of the triangulation: an upper circle for each edge, following its wires, and a lower one for each
triangle, reading the sides opposite the vertices `0`, `2`, `1`, the last with a negative sign. -/
theorem stateSum_eq_circleContraction {ι : Type i} [Fintype ι] [DecidableEq ι]
    {J : ι → FinDimModule k A} (hJ : IsCompleteSimpleFamily k J) {κ : Type*} [Fintype κ]
    (bA : Basis κ k A) {n g g' : ℕ} (point : Fin n ≃ T.Simplex 2 × Fin 3)
    (edgeNo : Fin g ≃ T.Simplex 1) (triNo : Fin g' ≃ T.Simplex 2)
    (upper : Fin g → List (Fin n)) (lower : Fin g' → List (Fin n)) (isPositive : Fin n → Bool)
    (hu : ∀ a, (upper a).Nodup) (hmem : ∀ a p, p ∈ upper a ↔ triangleSide (point p) = edgeNo a)
    (hstep : ∀ a, ∀ p ∈ upper a, IsWireStep T (point p) (point ((upper a).formPerm p)))
    (hlower : ∀ j, lower j =
      [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)])
    (hsign : ∀ p, isPositive p = decide ((point p).2 ≠ 1)) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.stateSum k T J hJ =
      (finrank k A : k)⁻¹ ^ (Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 2)) *
        circleContraction k A bA upper lower isPositive := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  classical
  let W : T.Simplex 1 → List (T.Simplex 2 × Fin 3) := fun e => (upper (edgeNo.symm e)).map point
  have hWnd : ∀ e, (W e).Nodup := fun e => (hu _).map point.injective
  have hWmem : ∀ e p, p ∈ W e ↔ triangleSide p = e := fun e p => by
    rw [← edgeNo.apply_symm_apply e, ← point.apply_symm_apply p, ← hmem, List.mem_map]
    constructor
    · rintro ⟨q, hq, h⟩
      rw [point.injective h] at hq
      simpa [W] using hq
    · exact fun h => ⟨_, by simpa using h, rfl⟩
  have hWstep : ∀ e, ∀ p ∈ W e, IsWireStep T p ((W e).formPerm p) := fun e p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hperm : (W e).formPerm (point q) = point ((upper (edgeNo.symm e)).formPerm q) := by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have hm' : m < (W e).length := by simpa [W] using hm
      rw [show point (upper (edgeNo.symm e))[m] = (W e)[m] by simp [W],
        List.formPerm_apply_getElem _ (hWnd e) m hm', List.formPerm_apply_getElem _ (hu _) m hm]
      simp [W]
    rw [hperm]
    exact hstep _ q hq
  rw [StateSum.stateSum, categoryDimension_eq hEnd hJ, pow_add, mul_assoc]
  refine congrArg ((finrank k A : k)⁻¹ ^ Fintype.card (T.Simplex 0) * ·) ?_
  simp only [simplicialInvariant_eq_sum_crossings T _ hEnd bA W hWnd hWmem hWstep, mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  refine congrArg ((finrank k A : k)⁻¹ ^ Fintype.card (T.Simplex 2) * ·) ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [circleContraction, ← (Equiv.arrowCongr point (Equiv.refl κ)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_comm (∏ i : Fin g, _)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← triNo.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [triangleTrace, hlower, mul_assoc]
  · refine Eq.trans (b := ∏ e : T.Simplex 1, ∑ c : ι, LinearMap.trace k (J c) ((J c).action
      ((W e).map fun p => signedElement k A (decide (p.2 ≠ 1))
        (bA (Equiv.arrowCongr point (Equiv.refl κ) f p))).prod) * qdim k (J c))
      (by rw [Fintype.prod_sum]) ((edgeNo.prod_comp _).symm.trans ?_)
    refine Finset.prod_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (sum_qdim_mul_trace hEnd hJ _)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    simp [W, Function.comp_def, hsign]

end

end Canon.Kuperberg
