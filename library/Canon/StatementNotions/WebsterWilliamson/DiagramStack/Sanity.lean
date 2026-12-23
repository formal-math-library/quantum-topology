import Canon.Lemmas.Braid.ClosureDiagram.Planar
import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraid

/-!
# Tests of the quotient stacks of labelled diagrams

* The unknot labelled `i`, with one marked point, gives the group `GL i`, acting on itself by
  conjugation.
* A crossing of strands labelled `i` and `j` gives the group `GL (i + j)`, on which block diagonal
  matrices act from both sides.
* A diagram has at least as many edges as strands through its vertices. It is closed, if the numbers
  are equal. The label is constant on the components.
* One more marked point does not change the quotient stack.
* The components of the closure of a braid word are the cycles of the permutation of the braid. So
  their labels are labels of the strands that agree where the braid is closed.
* Up to marked points the closure is the diagram `Braid.closureDiagram w`.
* For labels one, the stack of the closure is the stack `braidStack w k`.
-/

namespace WebsterWilliamson.DiagramStack.Sanity

open CategoryTheory LabelledDiagram Matrix QuotientStack Relation

noncomputable section

variable {A k : Type} [CommRing A] [CommRing k] [Algebra k A]

section Examples

variable (i j : ℕ)

/-- The standard diagram of the unknot labelled `i`, with one marked point. -/
def unknot : LabelledDiagram where
  Edge := Unit
  label _ := i
  Mark := Unit
  Crossing := Empty
  IsPositive := nofun
  ending := (Equiv.sumEmpty _ _).toEmbedding
  starting := (Equiv.sumEmpty _ _).toEmbedding
  label_starting _ := rfl

/-- The group of the unknot. -/
def unknotEdge : (diagramStack (unknot i) k).Group A ≃* GL (Fin i) A :=
  MulEquiv.piUnique (ι := Unit) fun _ ↦ GL (Fin i) A

/-- The space of the unknot. -/
def unknotVertex : (diagramStack (unknot i) k).Points A ≃ GL (Fin i) A where
  toFun x := x (.inl ())
  invFun g v := match v with | .inl _ => g
  left_inv _ := funext fun v ↦ match v with | .inl _ => rfl
  right_inv _ := rfl

/-- For the unknot the group `GL i` acts on itself by conjugation. -/
theorem unknotVertex_smul (t : (diagramStack (unknot i) k).Group A)
    (x : (diagramStack (unknot i) k).Points A) :
    unknotVertex i (t • x) = unknotEdge i t * unknotVertex i x * (unknotEdge i t)⁻¹ :=
  congrArg (fun g ↦ unknotEdge i t * unknotVertex i x * g⁻¹) (Units.ext rfl)

/-- A crossing of a strand labelled `i`, the upper one before the crossing, with a strand labelled
`j`. The edges are those that end and those that start at the crossing. -/
def crossing (positive : Prop) : LabelledDiagram where
  Edge := Fin 2 ⊕ Fin 2
  label := Sum.elim ![i, j] ![i, j]
  Mark := Empty
  Crossing := Unit
  IsPositive _ := positive
  ending := ((Equiv.emptySum _ _).trans (Equiv.punitProd _)).toEmbedding.trans .inl
  starting := ((Equiv.emptySum _ _).trans (Equiv.punitProd _)).toEmbedding.trans .inr
  label_starting _ := rfl

variable {i j} {positive : Prop}

/-- The group of a crossing: the upper and the lower edge that end there, and the upper and the
lower edge that start there. -/
def crossingEdges : (diagramStack (crossing i j positive) k).Group A ≃*
    GL (Fin i) A × GL (Fin j) A × GL (Fin j) A × GL (Fin i) A where
  toFun t := (t (.inl 0), t (.inl 1), t (.inr 1), t (.inr 0))
  invFun g s := match s with
    | .inl 0 => g.1
    | .inl 1 => g.2.1
    | .inr 0 => g.2.2.2
    | .inr 1 => g.2.2.1
  left_inv _ := funext fun s ↦ match s with
    | .inl 0 | .inl 1 | .inr 0 | .inr 1 => rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The space of a crossing. -/
def crossingVertex : (diagramStack (crossing i j positive) k).Points A ≃ GL (Fin (i + j)) A where
  toFun x := x (.inr ())
  invFun g v := match v with | .inr _ => g
  left_inv _ := funext fun v ↦ match v with | .inr _ => rfl
  right_inv _ := rfl

/-- At a crossing the element `(a, b, c, d)` of the group of the edges takes `x` to the product of
`x` with the block diagonal matrices of `a` and `b`, and of the inverses of `c` and `d`. -/
theorem crossingVertex_smul (t : (diagramStack (crossing i j positive) k).Group A)
    (x : (diagramStack (crossing i j positive) k).Points A) {a : GL (Fin i) A} {b : GL (Fin j) A}
    {c : GL (Fin j) A} {d : GL (Fin i) A} (h : crossingEdges t = (a, b, c, d)) :
    (crossingVertex (t • x)).1 =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.1 0 0 b.1) * (crossingVertex x).1 *
        reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm j i)))
          (finSumFinEquiv.trans (finCongr (Nat.add_comm j i)))
          (fromBlocks c⁻¹.1 0 0 d⁻¹.1) := by
  cases h
  rfl

end Examples

section Strands

variable (D : LabelledDiagram)

/-- An edge follows another one, if both belong to a strand through a vertex. -/
def Follows (e e' : D.Edge) : Prop := ∃ s, D.ending s = e ∧ D.starting s = e'

/-- An edge leads to another one through marked points. -/
def Leads : D.Edge → D.Edge → Prop :=
  ReflTransGen fun e e' ↦ ∃ v : D.Mark, D.ending (.inl v) = e ∧ D.starting (.inl v) = e'

variable {D}

instance : Finite (D.Mark ⊕ D.Crossing × Fin 2) :=
  have := D.finite
  .of_injective _ D.ending.injective

/-- There are at least as many edges as strands through the vertices. -/
theorem card_le : Nat.card (D.Mark ⊕ D.Crossing × Fin 2) ≤ Nat.card D.Edge :=
  have := D.finite
  Nat.card_le_card_of_injective _ D.ending.injective

/-- If the numbers are equal, then every edge ends at a vertex and starts at one. -/
theorem surjective_of_card_eq (h : Nat.card (D.Mark ⊕ D.Crossing × Fin 2) = Nat.card D.Edge) :
    Function.Surjective D.ending ∧ Function.Surjective D.starting := by
  have := D.finite
  exact ⟨(Nat.bijective_iff_injective_and_card _ |>.2 ⟨D.ending.injective, h⟩).2,
    (Nat.bijective_iff_injective_and_card _ |>.2 ⟨D.starting.injective, h⟩).2⟩

/-- The label is constant on the components. -/
theorem label_eq_of_eqvGen {e e' : D.Edge} (h : EqvGen (Follows D) e e') :
    D.label e = D.label e' := by
  induction h with
  | rel _ _ h => obtain ⟨s, rfl, rfl⟩ := h; exact (D.label_starting s).symm
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end Strands

section AddMark

variable (D : LabelledDiagram) (e : D.Edge)

/-- The strands through the vertices, if there is one more marked point. -/
def withMark : Option D.Mark ⊕ D.Crossing × Fin 2 ↪ Option (D.Mark ⊕ D.Crossing × Fin 2) :=
  ⟨Sum.elim (Option.map .inl) (some ∘ .inr), by rintro ((_ | v) | c) ((_ | v') | c') h <;> simp_all⟩

open Classical in
/-- The diagram with one more marked point on the edge `e`. The first part of this edge is the new
edge, and the second part is `e`. -/
def addMark : LabelledDiagram where
  Edge := Option D.Edge
  finite := have := D.finite; inferInstance
  label e' := e'.elim (D.label e) D.label
  Mark := Option D.Mark
  Crossing := D.Crossing
  IsPositive := D.IsPositive
  ending := (withMark D).trans D.ending.optionMap
  starting := ((withMark D).trans D.starting.optionMap).trans (Equiv.swap none (some e)).toEmbedding
  label_starting s := by
    have h (e' : Option D.Edge) :
        (Equiv.swap none (some e) e').elim (D.label e) D.label = e'.elim (D.label e) D.label := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    refine (h _).trans ?_
    obtain (_ | v) | c := s
    exacts [rfl, D.label_starting _, D.label_starting _]

variable {D}

/-- The elements of the groups of the edges: both parts of the divided edge have the same one. -/
def addMarkEdges : D.EdgeGroup A →* (addMark D e).EdgeGroup A where
  toFun t e' := match e' with
    | none => t e
    | some e' => t e'
  map_one' := funext fun e' ↦ match e' with | none | some _ => rfl
  map_mul' _ _ := funext fun e' ↦ match e' with | none | some _ => rfl

/-- The matrix of the new marked point is the unit matrix. -/
def addMarkVertices (x : D.VertexSpace A) : (addMark D e).VertexSpace A := fun v ↦ match v with
  | .inl none => 1
  | .inl (some v) => x (.inl v)
  | .inr c => x (.inr c)

theorem swap_cases [DecidableEq (Option D.Edge)] (e' : Option D.Edge) :
    (Equiv.swap none (some e) e', e') ∈
      ({(e', e'), (none, some e), (some e, none)} : Set (Option D.Edge × Option D.Edge)) := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem reindex_swap [DecidableEq (Option D.Edge)] (t : D.EdgeGroup A) (e' : Option D.Edge) {m : ℕ}
    (h : (addMark D e).label (Equiv.swap none (some e) e') = m) (h' : (addMark D e).label e' = m) :
    Units.map (reindexRingEquiv A (finCongr h)).toMonoidHom
      (addMarkEdges e t (Equiv.swap none (some e) e')) =
        Units.map (reindexRingEquiv A (finCongr h')).toMonoidHom (addMarkEdges e t e') := by
  have := swap_cases e e'
  generalize Equiv.swap none (some e) e' = e'' at h this ⊢
  obtain h₀ | h₀ | h₀ := this <;> cases h₀ <;> rfl

theorem blocks_swap [DecidableEq (Option D.Edge)] (t : D.EdgeGroup A) (e₁ e₂ : Option D.Edge)
    {m : ℕ} (h : (addMark D e).label (Equiv.swap none (some e) e₁) +
      (addMark D e).label (Equiv.swap none (some e) e₂) = m)
    (h' : (addMark D e).label e₁ + (addMark D e).label e₂ = m) :
    blocks h (addMarkEdges e t (Equiv.swap none (some e) e₁),
      addMarkEdges e t (Equiv.swap none (some e) e₂)) =
        blocks h' (addMarkEdges e t e₁, addMarkEdges e t e₂) := by
  have h₁ := swap_cases e e₁
  have h₂ := swap_cases e e₂
  generalize Equiv.swap none (some e) e₁ = e₁' at h h₁ ⊢
  generalize Equiv.swap none (some e) e₂ = e₂' at h h₂ ⊢
  obtain h₁ | h₁ | h₁ := h₁ <;> obtain h₂ | h₂ | h₂ := h₂ <;> cases h₁ <;> cases h₂ <;> rfl

open Classical in
theorem outward_new (t : (addMark D e).EdgeGroup A) :
    outward (D := addMark D e) (.inl none) t = (id (t (some e)) : GL (Fin (D.label e)) A) := by
  have key (e' : Option D.Edge) (h : some e = e') (h' : (addMark D e).label e' = D.label e) :
      Units.map (reindexRingEquiv A (finCongr h')).toMonoidHom (t e') = id (t (some e)) := by
    subst h
    exact Units.ext rfl
  exact key (Equiv.swap none (some e) none) (Equiv.swap_apply_left ..).symm _

open Classical in
theorem outward_mark (t : D.EdgeGroup A) (v : D.Mark) :
    outward (D := addMark D e) (.inl (some v)) (addMarkEdges e t) = outward (D := D) (.inl v) t :=
  reindex_swap e t (some _) _ _

open Classical in
theorem outward_crossing (t : D.EdgeGroup A) (c : D.Crossing) :
    outward (D := addMark D e) (.inr c) (addMarkEdges e t) = outward (D := D) (.inr c) t :=
  blocks_swap e t (some _) (some _) _ _

theorem inward_mul_inv_outward_new (t : D.EdgeGroup A) :
    inward (D := addMark D e) (.inl none) (addMarkEdges e t) * 1 *
      (outward (D := addMark D e) (.inl none) (addMarkEdges e t))⁻¹ = 1 := by
  rw [outward_new, mul_one]
  exact mul_inv_cancel (t e)

variable (k) in
/-- The diagram with one more marked point has the same quotient stack. -/
def addMarkMap : (diagramStack D k).Map (diagramStack (addMark D e) k) where
  onGroup _ _ _ := addMarkEdges e
  onPoints := addMarkVertices e
  onGroup_mapGroup _ _ := funext fun e' ↦ match e' with | none | some _ => rfl
  onPoints_mapPoint f _ := funext fun v ↦ match v with
    | .inl none => (map_one (GeneralLinearGroup.map f.toRingHom)).symm
    | .inl (some _) | .inr _ => rfl
  onPoints_smul t x := funext fun v ↦ match v with
    | .inl none => (inward_mul_inv_outward_new e t).symm
    | .inl (some v) => congrArg (fun g ↦ inward (D := D) (.inl v) t * x (.inl v) * g⁻¹)
      (outward_mark e t v).symm
    | .inr c => congrArg (fun g ↦ inward (D := D) (.inr c) t * x (.inr c) * g⁻¹)
      (outward_crossing e t c).symm

/-- The matrix of the new marked point. -/
def newMatrix (y : (diagramStack (addMark D e) k).Points A) : GL (Fin (D.label e)) A :=
  y (.inl none)

/-- The elements of the groups of the two parts of the divided edge. -/
def parts (t : (diagramStack (addMark D e) k).Group A) :
    GL (Fin (D.label e)) A × GL (Fin (D.label e)) A :=
  (t none, t (some e))

theorem newMatrix_smul (t : (diagramStack (addMark D e) k).Group A)
    (y : (diagramStack (addMark D e) k).Points A) :
    newMatrix e (t • y) = (parts e t).1 * newMatrix e y * (parts e t).2⁻¹ :=
  congrArg (fun g ↦ (parts e t).1 * newMatrix e y * g⁻¹) (outward_new e t)

/-- Every point of the new diagram is isomorphic to one of the old diagram. -/
theorem exists_smul_addMarkMap (y : (diagramStack (addMark D e) k).Points A) :
    ∃ (t : (diagramStack (addMark D e) k).Group A) (x : (diagramStack D k).Points A),
      t • (addMarkMap k e).onPoints x = y := by
  let t : (diagramStack (addMark D e) k).Group A := fun e' : Option D.Edge ↦ match e' with
    | none => y (.inl none)
    | some _ => 1
  let x : (diagramStack D k).Points A := fun v : D.Mark ⊕ D.Crossing ↦ match v with
    | .inl v => (t⁻¹ • y) (.inl (some v))
    | .inr c => (t⁻¹ • y) (.inr c)
  have h : newMatrix e (t⁻¹ • y) = 1 := by
    rw [newMatrix_smul]
    change (newMatrix e y)⁻¹ * newMatrix e y * (1⁻¹)⁻¹ = 1
    simp
  exact ⟨t, x, eq_inv_smul_iff.1 (funext fun v ↦ match v with
    | .inl none => h.symm
    | .inl (some _) | .inr _ => rfl)⟩

/-- The isomorphisms of two points are the same for both diagrams. -/
theorem existsUnique_addMarkMap {x x' : (diagramStack D k).Points A}
    {t : (diagramStack (addMark D e) k).Group A}
    (h : t • (addMarkMap k e).onPoints x = (addMarkMap k e).onPoints x') :
    ∃! s, (addMarkMap k e).onGroup A s = t ∧ s • x = x' := by
  have h₀ : (parts e t).1 = (parts e t).2 := by
    have h' := (newMatrix_smul e t _).symm.trans (congrArg (newMatrix e) h)
    exact mul_inv_eq_one.1 ((congrArg (· * _) (mul_one _)).symm.trans h')
  have h₁ : (addMarkMap k e).onGroup A (fun e' ↦ t (some e')) = t :=
    funext fun e' ↦ match e' with
      | none => h₀.symm
      | some _ => rfl
  refine ⟨fun e' ↦ t (some e'), ⟨h₁, ?_⟩, fun s hs ↦ funext fun e' ↦ congrFun hs.1 (some e')⟩
  have h₂ := ((addMarkMap k e).onPoints_smul _ x).trans ((congrArg (· • _) h₁).trans h)
  exact funext fun v ↦ match v with
    | .inl v => congrFun h₂ (.inl (some v))
    | .inr c => congrFun h₂ (.inr c)

end AddMark

section ClosedBraid

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ)

theorem range_vertexEdge : Set.range (vertexEdge w) = Set.univ :=
  Set.eq_univ_of_forall fun e ↦ if h : e ∈ Set.range (letterEdge w) then
    h.elim fun a h ↦ ⟨.inr a, h⟩ else ⟨.inl ⟨e, h⟩, rfl⟩

theorem follows_closedBraid {e e' : Fin (w.length + 1) × Fin n} :
    Follows (closedBraid w i) e e' ↔ nextEdge w e = e' := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨s, rfl⟩ := range_vertexEdge w ▸ Set.mem_univ e
    exact ⟨s, rfl, rfl⟩

theorem nextEdge_pow (a : ℕ) (ha : a ≤ w.length) (p : Fin n) : (nextEdge w ^ a) (0, p) =
    (⟨a, Nat.lt_succ_of_le ha⟩, Braid.strandPerm (w.take a) p) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_lt ha)]
    refine (nextEdge_castSucc ⟨a, ha⟩ _).trans (Prod.ext (Fin.coeSucc_eq_succ ..) ?_)
    rw [List.take_succ_eq_append_getElem ha, Braid.strandPerm_append]
    rfl

theorem nextEdge_last (q : Fin n) : nextEdge w (Fin.last w.length, q) = (0, q) := by
  simp [nextEdge]

theorem nextEdge_pow_length (p : Fin n) :
    (nextEdge w ^ (w.length + 1)) (0, p) = (0, Braid.strandPerm w p) := by
  rw [pow_succ', Equiv.Perm.mul_apply, nextEdge_pow w _ le_rfl, List.take_length]
  exact nextEdge_last w _

theorem val_nextEdge_pow (m : ℕ) (p : Fin n) :
    ((nextEdge w ^ m) (0, p)).1.val = m % (w.length + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine (Fin.val_add _ 1).trans ?_
    rw [ih, Fin.val_one', ← Nat.add_mod]

theorem nextEdge_pow_mul (m : ℕ) (p : Fin n) :
    (nextEdge w ^ ((w.length + 1) * m)) (0, p) = (0, (Braid.strandPerm w ^ m) p) := by
  rw [pow_mul]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, nextEdge_pow_length, pow_succ', Equiv.Perm.mul_apply]

theorem eqvGen_follows_iff {e e' : Fin (w.length + 1) × Fin n} :
    EqvGen (Follows (closedBraid w i)) e e' ↔ (nextEdge w).SameCycle e e' := by
  constructor
  · intro h
    induction h with
    | rel e e' h => exact ⟨1, (follows_closedBraid w i).1 h⟩
    | refl => exact .refl _ _
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  · intro h
    obtain ⟨m, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact .trans _ _ _ ih (.rel _ _ ((follows_closedBraid w i).2 rfl))

/-- The components of the closure are the cycles of the permutation of the braid. -/
theorem eqvGen_closedBraid_iff (p q : Fin n) :
    EqvGen (Follows (closedBraid w i)) ((0 : Fin (w.length + 1)), p) ((0 : Fin (w.length + 1)), q) ↔
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle p q := by
  rw [eqvGen_follows_iff, ← Equiv.Perm.sameCycle_inv (f := Braid.BraidGroup.toPerm n _),
    ← Braid.strandPerm_eq_toPerm_inv]
  constructor
  · intro h
    obtain ⟨m, -, hm⟩ := h.exists_pow_eq'
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero ((val_nextEdge_pow w m p).symm.trans congr(($hm).1.1))
    rw [nextEdge_pow_mul] at hm
    exact ⟨m, congrArg Prod.snd hm⟩
  · intro h
    obtain ⟨m, -, rfl⟩ := h.exists_pow_eq'
    exact ⟨((w.length + 1) * m : ℕ), nextEdge_pow_mul w m p⟩

theorem exists_sameCycle (e : Fin (w.length + 1) × Fin n) :
    ∃ p, (nextEdge w).SameCycle (0, p) e := by
  obtain ⟨a, q⟩ := e
  refine ⟨(Braid.strandPerm (w.take a))⁻¹ q, a, ?_⟩
  exact (nextEdge_pow w a a.is_le _).trans (Prod.ext rfl (Equiv.apply_symm_apply _ _))

/-- If the labels of the strands of a braid agree where it is closed, then they are those of one
labelling of the components of the closure. -/
theorem existsUnique_label_eq (c : Fin n → ℕ) (hc : ∀ p,
    c (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) p) = c p) :
    ∃! i, ∀ p : Fin n, (closedBraid w i).label ((0 : Fin (w.length + 1)), p) = c p := by
  have key {p q : Fin n} (h : (nextEdge w).SameCycle (0, p) (0, q)) : c p = c q := by
    obtain ⟨m, -, rfl⟩ := ((eqvGen_closedBraid_iff w 1 p q).1
      ((eqvGen_follows_iff w 1).2 h)).exists_pow_eq'
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
  choose f hf using exists_sameCycle w
  refine ⟨Quotient.lift (c ∘ f) fun e e' h ↦ key ((hf e).trans (h.trans (hf e').symm)),
    fun p ↦ key (hf (0, p)), fun i hi ↦ funext fun a ↦ ?_⟩
  induction a using Quotient.inductionOn with
  | h e => exact (congrArg i (Quotient.sound (hf e).symm)).trans (hi (f e))

theorem leads_succ (t : Fin w.length) (p : Fin n) :
    Leads (closedBraid w i) (t.succ, p) ((finRotate _ t).castSucc, p) := by
  by_cases h : t.val + 1 < w.length
  · rw [show t.succ = (finRotate _ t).castSucc from Fin.ext
      ((Braid.val_finRotate t).trans (Nat.mod_eq_of_lt h)).symm]
    exact .refl
  · replace h : t.val + 1 = w.length := by omega
    rw [show t.succ = Fin.last _ from Fin.ext h, show (finRotate _ t).castSucc = 0 from Fin.ext
      ((Braid.val_finRotate t).trans (by rw [h, Nat.mod_self]; rfl))]
    have hp : (Fin.last w.length, p) ∉ Set.range (letterEdge w) := by
      rintro ⟨a, ha⟩
      exact (Fin.castSucc_lt_last a.1).ne congr(($ha).1)
    exact .single ⟨⟨_, hp⟩, rfl, nextEdge_last w p⟩

theorem mem_range_letterEdge {t : Fin w.length} {p : Fin n} :
    (t.castSucc, p) ∈ Set.range (letterEdge w) ↔ Braid.Touches w p t := by
  constructor
  · rintro ⟨⟨c, s⟩, h⟩
    obtain rfl : c = t := Fin.castSucc_injective _ congr(($h).1)
    obtain rfl := congr(($h).2)
    fin_cases s
    exacts [.inl rfl, .inr rfl]
  · rintro (h | h)
    exacts [⟨(t, 0), Prod.ext rfl (Fin.ext h.symm)⟩, ⟨(t, 1), Prod.ext rfl (Fin.ext h.symm)⟩]

open Braid ClosureModel in
theorem leads_of_isFirstTouch {t c : Fin w.length} {p : Fin n} (h : IsFirstTouch w p t c) :
    Leads (closedBraid w i) (t.castSucc, p) (c.castSucc, p) := by
  obtain ⟨m, rfl, h, h'⟩ := h
  induction m generalizing t with
  | zero => exact .refl
  | succ m ih =>
    have ht : (t.castSucc, p) ∉ Set.range (letterEdge w) :=
      fun ht ↦ h' 0 m.succ_pos ((mem_range_letterEdge w).1 ht)
    have e : nextEdge w (t.castSucc, p) = (t.succ, p) :=
      (nextEdge_of_notMem ht).trans (Prod.ext (Fin.coeSucc_eq_succ ..) rfl)
    refine .head ⟨⟨_, ht⟩, rfl, e⟩ ((leads_succ w i t p).trans ?_)
    rw [← finRotate_pow_apply_finRotate] at h ⊢
    exact ih h fun i hi ↦ by
      rw [finRotate_pow_apply_finRotate]
      exact h' _ (Nat.succ_lt_succ hi)

open Braid in
/-- The strands of the closure run through the crossings as in the diagram `closureDiagram w`. -/
theorem leads_closedBraid {a b : Fin w.length} {s s' : Fin 2}
    (h : (closureDiagram w).edge (a, ![0, 3] s) = (b, ![2, 1] s')) :
    Leads (closedBraid w i) ((closedBraid w i).starting (.inr (a, s)))
      ((closedBraid w i).ending (.inr (b, s'))) := by
  set p := dartPosition w (a, ![0, 3] s) with hp
  have ha : (letterEdge w (a, 1 - s)).2.1 = p := by fin_cases s <;> rfl
  have hb : (letterEdge w (b, s')).2.1 = dartPosition w (b, ![2, 1] s') := by
    fin_cases s' <;> rfl
  have h₀ : closureEdge w (a, ![0, 3] s) = (nextLetterAt w p a, dartAt w _ p false) :=
    if_pos (by fin_cases s; exacts [.inl rfl, .inr rfl])
  have h₁ : nextLetterAt w p a = b := congrArg Prod.fst (h₀.symm.trans h)
  have h₂ : dartAt w b p false = ![2, 1] s' := by
    rw [← h₁]
    exact congrArg Prod.snd (h₀.symm.trans h)
  have h₃ : ClosureModel.IsFirstTouch w p (finRotate _ a) b := by
    rw [← h₁]
    exact ClosureModel.isFirstTouch_nextLetterAt ((mem_lettersAt ..).1
      (mem_lettersAt_dartPosition w (a, _)))
  have h₄ : (letterEdge w (b, s')).2 = (letterEdge w (a, 1 - s)).2 := Fin.ext <| by
    rw [hb, ha, ← h₂, dartPosition_dartAt w ((mem_lettersAt ..).2 h₃.choose_spec.2.1)]
  have e₁ : nextEdge w (letterEdge w (a, s)) = (a.succ, (letterEdge w (a, 1 - s)).2) :=
    (nextEdge_letterEdge a s).trans (Prod.ext (Fin.coeSucc_eq_succ ..) rfl)
  have e₂ : letterEdge w (b, s') = (b.castSucc, (letterEdge w (a, 1 - s)).2) := Prod.ext rfl h₄
  change Leads (closedBraid w i) (nextEdge w (letterEdge w (a, s))) (letterEdge w (b, s'))
  rw [e₁, e₂]
  exact (leads_succ w i a _).trans (leads_of_isFirstTouch w i (ha ▸ h₃))

open Braid in
/-- The letters `σ` are the positive crossings, as in the diagram `closureDiagram w`. -/
theorem isPositive_closedBraid_iff (a : Fin w.length) :
    (closedBraid w i).IsPositive a ↔ (closureDiagram w).sign (closureOrientation w) a = 1 :=
  (sign_closureOrientation_eq_one_iff w a).symm

variable (k) in
/-- For labels one, the stack of the closure is the stack of the braid word. -/
theorem exists_bijective_map : ∃ φ : (braidStack w k).Map (diagramStack (uncolouredClosure w) k),
    ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A) ∧
      Function.Bijective (φ.onPoints (A := A)) :=
  ⟨closedBraidMap w k, fun _ _ _ ↦
    ⟨bijective_closedBraidMap_onGroup w k, bijective_closedBraidMap_onPoints w k⟩⟩

end ClosedBraid

end

end WebsterWilliamson.DiagramStack.Sanity
