import Canon.RepresentationTheory.Deligne.Classical
import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.BraidAction
import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Generic
import Canon.Lemmas.ComplementaryLemmas.BrauerCategory.Image
import Canon.Lemmas.CategoryTheory.DeligneEnvelope.Envelope
import Mathlib.CategoryTheory.Idempotents.Biproducts

namespace CategoryTheory

open MonoidalCategory

namespace PartitionDiagram

variable {n m l : ℕ}

/-- The composite of two single diagrams. -/
theorem linComp_single' {R : Type*} [CommRing R]
    (w : PartitionDiagram n m → PartitionDiagram m l → R) (p : PartitionDiagram n m)
    (q : PartitionDiagram m l) :
    linComp w (Finsupp.single p 1) (Finsupp.single q 1) = Finsupp.single (p.comp q) (w p q) := by
  simp only [linComp]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;>
    simp only [mul_one, mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero]

/-- In the stacking of two one-block diagrams every point meets the middle. -/
theorem stack_top_top_mid' (i : Fin m) (x : Fin n ⊕ Fin m ⊕ Fin l) :
    ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l)) x (Sum.inr (Sum.inl i)) := by
  rcases x with a | b | c
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inl a, Sum.inr i, rfl, rfl, trivial⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr b, Sum.inr i, rfl, rfl, trivial⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inr c, Sum.inl i, rfl, rfl, trivial⟩)

/-- A closed middle (`[0] → [m] → [0]`, `m ≠ 0`) is one loop. -/
theorem loops_top_top_closed' (i : Fin m) :
    (⊤ : PartitionDiagram 0 m).loops (⊤ : PartitionDiagram m 0) = 1 := by
  have : Subsingleton (_root_.Quotient
      ((⊤ : PartitionDiagram 0 m).stack (⊤ : PartitionDiagram m 0))) :=
    ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun x y => _root_.Quotient.sound
      (Relation.EqvGen.trans _ _ _ (stack_top_top_mid' i x)
        (Relation.EqvGen.symm _ _ (stack_top_top_mid' i y)))⟩
  unfold loops
  refine Nat.card_eq_one_iff_unique.2
    ⟨inferInstance, ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl i)), fun x _ => ?_⟩⟩⟩
  rcases x with a | b | c
  · exact a.elim0
  · exact ⟨b, rfl⟩
  · exact c.elim0

/-- Every diagram `[0] → [0]` is the identity (the empty partition). -/
theorem eq_identity_zero' (p : PartitionDiagram 0 0) : p = identity 0 :=
  Setoid.ext fun x _ => by rcases x with x | x <;> exact x.elim0

/-- `⊤` is the kernel of a constant map. -/
theorem top_eq_ker {α : Type*} : (⊤ : Setoid α) = Setoid.ker fun _ : α => () :=
  Setoid.ext fun _ _ => iff_of_true trivial (Setoid.ker_def.2 rfl)

/-- In the stacking of the cup `[0] → [2]` on the crossing every point meets `0`. -/
theorem stack_top_swap_mid (x : Fin 0 ⊕ Fin 2 ⊕ Fin 2) :
    ((⊤ : PartitionDiagram 0 2).stack swap) x (Sum.inr (Sum.inl 0)) := by
  have hm : ∀ i : Fin 2, ((⊤ : PartitionDiagram 0 2).stack swap) (Sum.inr (Sum.inl i))
      (Sum.inr (Sum.inl 0)) := fun i =>
    Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr i, Sum.inr 0, rfl, rfl, trivial⟩)
  rcases x with a | b | c
  · exact a.elim0
  · exact hm b
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _
      (Or.inr ⟨Sum.inr c, Sum.inl (Fin.rev c), rfl, rfl, Setoid.ker_def.2 rfl⟩)) (hm _)

/-- The cup followed by the crossing is the cup, with no closed loop. -/
theorem top_comp_swap :
    (⊤ : PartitionDiagram 0 2).comp swap = ⊤ ∧
      (⊤ : PartitionDiagram 0 2).loops swap = 0 := by
  have hs : Subsingleton (_root_.Quotient ((⊤ : PartitionDiagram 0 2).stack swap)) :=
    ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun x y => _root_.Quotient.sound
      (Relation.EqvGen.trans _ _ _ (stack_top_swap_mid x)
        (Relation.EqvGen.symm _ _ (stack_top_swap_mid y)))⟩
  refine ⟨Setoid.ext fun a b => iff_of_true ((Setoid.comap_rel _ _ _ _).2
    (Relation.EqvGen.trans _ _ _ (stack_top_swap_mid _)
      (Relation.EqvGen.symm _ _ (stack_top_swap_mid _)))) trivial, ?_⟩
  unfold loops
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun c => ?_⟩)
  obtain ⟨b, hb⟩ := c.2 (Sum.inr (Sum.inr 0)) (hs.elim _ _)
  cases hb

/-- A cup `[0] → [2]` is a Brauer diagram.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem top_zero_two_isBrauer : (⊤ : PartitionDiagram 0 2).IsBrauer := by
  rw [top_eq_ker]; unfold IsBrauer; simp only [Setoid.ker_def]; decide

/-- The crossing `[2] → [2]` is a Brauer diagram.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem swap_isBrauer : swap.IsBrauer := by
  unfold IsBrauer swap; simp only [Setoid.ker_def]; decide

/-- A three-point block (`⊤ : [2] → [1]`) is not a Brauer diagram.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem top_two_one_not_isBrauer : ¬ (⊤ : PartitionDiagram 2 1).IsBrauer := by
  rw [top_eq_ker]; unfold IsBrauer; simp only [Setoid.ker_def]; decide

/-- The all-singletons diagram `[1] → [1]` is not a Brauer diagram.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem ker_id_not_isBrauer : ¬ IsBrauer (Setoid.ker id : PartitionDiagram 1 1) := by
  unfold IsBrauer; simp only [Setoid.ker_def]; decide

/-- The cup `[0, 0] → [1, 1]` (a `V`–`V*` pair) is walled.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem cup_isWalled : (⊤ : PartitionDiagram (0 + 0) (1 + 1)).IsWalled 0 1 := by
  rw [top_eq_ker]; unfold IsWalled IsBrauer walledSide; simp only [Setoid.ker_def]; decide

/-- The cap `[1, 1] → [0, 0]` is walled.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem cap_isWalled : (⊤ : PartitionDiagram (1 + 1) (0 + 0)).IsWalled 1 0 := by
  rw [top_eq_ker]; unfold IsWalled IsBrauer walledSide; simp only [Setoid.ker_def]; decide

/-- A cup `[0, 0] → [2, 0]` (two `V` heads joined) is a Brauer diagram but not walled.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem cup_vector_vector_not_isWalled :
    ¬ (⊤ : PartitionDiagram (0 + 0) (2 + 0)).IsWalled 0 2 := by
  rw [top_eq_ker]; unfold IsWalled IsBrauer walledSide; simp only [Setoid.ker_def]; decide

/-- `e` joins the two inputs and the two outputs (`coev_V ∘ ev_V` on `[1, 1]`). -/
@[instance_reducible]
def capCup : PartitionDiagram 2 2 := Setoid.ker (Sum.elim (fun _ => false) fun _ => true)

/-- `coev ∘ ev` (`A` with `A² = t A`) is a basis diagram of `B_{1,1}(t)`.
Catalogue: qt-def-walled-brauer-algebra. -/
theorem capCup_isWalled : capCup.IsWalled 1 1 :=
  ⟨by unfold IsBrauer capCup; simp only [Setoid.ker_def]; decide,
    by unfold walledSide capCup; simp only [Setoid.ker_def]; decide⟩

/-- `coev ∘ ev` is not a permutation: no basis element of `B_{2,0}(t) = k S_2`.
Catalogue: qt-def-walled-brauer-algebra. -/
theorem capCup_not_isWalled_two : ¬ capCup.IsWalled 2 2 := fun h =>
  absurd h.2 (by unfold walledSide capCup; simp only [Setoid.ker_def]; decide)

/-- The identity `[1, 1] → [1, 1]` is walled.
Catalogue: qt-def-walled-brauer-algebra. -/
theorem identity_two_isWalled : (identity 2).IsWalled 1 1 := by
  unfold IsWalled IsBrauer walledSide identity; simp only [Setoid.ker_def]; decide

/-- The walled block swap of `[1, 0]` with `[1, 0]` is the crossing. -/
theorem walledBraid_one_zero : walledBraid 1 0 1 0 = swap := by
  apply Setoid.ext
  unfold walledBraid braid swap walledShuffle
  simp only [Setoid.comap_rel, Setoid.ker_def]
  decide

/-- The block swap of `[1]` with `[1]` is the crossing. -/
theorem classical_braid_one_one : braid 1 1 = swap := by
  apply Setoid.ext
  unfold braid swap
  simp only [Setoid.ker_def]
  decide

/-- Two points lie in one block of the kernel-defined juxtaposition iff their labels
agree. -/
theorem sum_map_mk_ker_eq_iff {α β γ δ : Type*} (g : α → γ) (h : β → δ) (a b : α ⊕ β) :
    Sum.map (_root_.Quotient.mk (Setoid.ker g)) (_root_.Quotient.mk (Setoid.ker h)) a =
      Sum.map (_root_.Quotient.mk (Setoid.ker g)) (_root_.Quotient.mk (Setoid.ker h)) b ↔
      Sum.map g h a = Sum.map g h b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Quotient.eq, Setoid.ker_def]

/-- The diagram `[1, 0] → [2, 1]` with blocks `{in 0, out 1}` and `{out 0, out 2}`
(`cup ⊗ 1_V`: the cup joins the first `V` and the `V*`, the strand runs to the second `V`). -/
@[instance_reducible]
def walledCupId : PartitionDiagram (0 + 1 + (0 + 0)) (1 + 1 + (1 + 0)) :=
  Setoid.ker (Sum.elim (fun _ => (0 : Fin 2)) fun j => if (j : ℕ) = 1 then 0 else 1)

/-- The identity `[1, 0] → [1, 0]` is walled. -/
theorem identity_one_isWalled : (identity (1 + 0)).IsWalled 1 1 := by
  unfold IsWalled IsBrauer walledSide identity; simp only [Setoid.ker_def]; decide

/-- `walledCupId` is walled (its cup joins a `V` head to a `V*` tail). -/
theorem walledCupId_isWalled : walledCupId.IsWalled (0 + 1) (1 + 1) := by
  unfold IsWalled IsBrauer walledSide walledCupId; simp only [Setoid.ker_def]; decide

/-- The walled block swap of `[1, 0]` with `[0, 1]` is the identity of `[1, 1]`. -/
theorem walledBraid_one_zero_zero_one : walledBraid 1 0 0 1 = identity 2 := by
  apply Setoid.ext
  unfold walledBraid braid walledShuffle identity
  simp only [Setoid.comap_rel, Setoid.ker_def]
  decide

/-- The identity `[1] → [1]` is a Brauer diagram. -/
theorem identity_one_isBrauer : (identity 1).IsBrauer := by
  unfold IsBrauer identity; simp only [Setoid.ker_def]; decide

/-- The juxtaposition of two through-strands is the identity of `[2]`. -/
theorem tensor_identity_one_self : (identity 1).tensor (identity 1) = identity (1 + 1) := by
  apply Setoid.ext
  unfold tensor identity
  simp only [Setoid.ker_def, sum_map_mk_ker_eq_iff]
  decide

/-- The permutation diagram of the identity permutation is the identity diagram.
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
theorem ofPerm_one (n : ℕ) : ofPerm (1 : Equiv.Perm (Fin n)) = identity n := rfl

/-- `capCup` stacked on `capCup` has three blocks: inputs, middle, outputs. -/
theorem capCup_stack : capCup.stack capCup =
    Setoid.ker (Sum.elim (fun _ : Fin 2 => (0 : Fin 3))
      (Sum.elim (fun _ : Fin 2 => (1 : Fin 3)) fun _ => 2)) := by
  refine le_antisymm (Setoid.eqvGen_le ?_) fun x y hxy => ?_
  · rintro x y (⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩) <;>
      rcases a with a | a <;> rcases b with b | b <;>
      first | rfl | exact absurd h (by
        unfold capCup
        simp only [Setoid.ker_def, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
          Bool.true_eq_false, not_false_eq_true])
  · rcases x with a | b | c <;> rcases y with a' | b' | c' <;>
      first
      | exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inl a, Sum.inl a', rfl, rfl, rfl⟩)
      | exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr b, Sum.inr b', rfl, rfl, rfl⟩)
      | exact Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inr c, Sum.inr c', rfl, rfl, rfl⟩)
      | exact absurd hxy (by
          simp only [Setoid.ker_def, Fin.isValue, Sum.elim_inl, Sum.elim_inr, zero_ne_one,
            one_ne_zero, Fin.reduceEq, not_false_eq_true])

/-- `A ∘ A = A` for the diagram `A = coev ∘ ev` (up to the closed loop). -/
theorem capCup_comp_capCup : capCup.comp capCup = capCup := by
  unfold comp; rw [capCup_stack]
  apply Setoid.ext; unfold capCup
  simp only [Setoid.comap_rel, Setoid.ker_def]
  decide

/-- `A ∘ A` closes exactly one loop (the middle block). -/
theorem capCup_loops_capCup : capCup.loops capCup = 1 := by
  unfold loops; rw [capCup_stack]
  have hm : ∀ x : Fin 2 ⊕ Fin 2 ⊕ Fin 2, _root_.Quotient.mk (Setoid.ker (Sum.elim
      (fun _ : Fin 2 => (0 : Fin 3)) (Sum.elim (fun _ : Fin 2 => (1 : Fin 3)) fun _ => 2))) x =
      _root_.Quotient.mk _ (Sum.inr (Sum.inl 0)) → ∃ b, x = Sum.inr (Sum.inl b) := by
    intro x hx
    have := _root_.Quotient.exact hx
    rcases x with a | b | c
    · exact absurd this (by
      simp only [Fin.isValue, Setoid.ker_def, Sum.elim_inl, Sum.elim_inr, zero_ne_one,
        not_false_eq_true])
    · exact ⟨b, rfl⟩
    · exact absurd this (by
      simp only [Fin.isValue, Setoid.ker_def, Sum.elim_inr, Sum.elim_inl, Fin.reduceEq,
        not_false_eq_true])
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun c d => Subtype.ext ?_⟩, ⟨⟨_, hm⟩⟩⟩
  obtain ⟨c, hc⟩ := c; obtain ⟨d, hd⟩ := d
  induction c using _root_.Quotient.inductionOn with | h x => ?_
  induction d using _root_.Quotient.inductionOn with | h y => ?_
  obtain ⟨b, rfl⟩ := hc x rfl
  obtain ⟨b', rfl⟩ := hd y rfl
  exact _root_.Quotient.sound rfl

end PartitionDiagram

open PartitionDiagram

namespace DiagramCategory

variable {k : Type*} [CommRing k] {t : k} {ι : Type} {size : ι → ℕ}
  {P : ∀ X Y : ι, PartitionDiagram (size X) (size Y) → Prop}

/-- An admissible diagram, pushed back to partition diagrams, is itself. -/
theorem mapDomain_ofDiagram {X Y : DiagramCategory k t size P}
    (p : PartitionDiagram (size X.as) (size Y.as)) (hp : P X.as Y.as p) :
    Finsupp.mapDomain Subtype.val (ofDiagram p : X ⟶ Y) = Finsupp.single p 1 := by
  classical
  have : (ofDiagram p : X ⟶ Y) = Finsupp.single (⟨p, hp⟩ : {q // P X.as Y.as q}) 1 := by
    apply Finsupp.ext
    rintro ⟨q, hq⟩
    rw [ofDiagram, Finsupp.subtypeDomain_apply]
    by_cases h : p = q
    · subst h; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, if_neg h, Finsupp.single_apply,
        if_neg (fun e => h (congrArg Subtype.val e))]
  rw [this, Finsupp.mapDomain_single]

/-- The composite of two admissible diagrams. -/
theorem ofDiagram_comp_ofDiagram {X Y Z : DiagramCategory k t size P}
    (p : PartitionDiagram (size X.as) (size Y.as)) (q : PartitionDiagram (size Y.as) (size Z.as))
    (hp : P X.as Y.as p) (hq : P Y.as Z.as q) :
    (ofDiagram p : X ⟶ Y) ≫ (ofDiagram q : Y ⟶ Z) =
      t ^ p.loops q • ofDiagram (p.comp q) := by
  change Finsupp.subtypeDomain _ (PartitionDiagram.linComp _
    (Finsupp.mapDomain Subtype.val (ofDiagram p : X ⟶ Y))
    (Finsupp.mapDomain Subtype.val (ofDiagram q : Y ⟶ Z))) = _
  classical
  rw [mapDomain_ofDiagram p hp, mapDomain_ofDiagram q hq, linComp_single']
  apply Finsupp.ext
  intro r
  change _ = (t ^ p.loops q • (Finsupp.subtypeDomain _ (Finsupp.single (p.comp q) 1) :
    {x // P X.as Z.as x} →₀ k)) r
  rw [Finsupp.smul_apply]
  simp only [Finsupp.subtypeDomain_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

end DiagramCategory

section Diagrams

variable {k : Type*} [CommRing k] {t : k}

/-- In `Rep(GL_t)`, cup then cap is `t` (one closed loop; `dim [1, 0] = t`).
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.cup_comp_cap :
    (DiagramCategory.ofDiagram ⊤ : (⟨(0, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(1, 1)⟩) ≫
      (DiagramCategory.ofDiagram ⊤ : (⟨(1, 1)⟩ : WalledBrauerCategory k t) ⟶ ⟨(0, 0)⟩) =
      t • 𝟙 _ := by
  rw [DiagramCategory.ofDiagram_comp_ofDiagram _ _ cup_isWalled cap_isWalled,
    loops_top_top_closed' (0 : Fin (1 + 1)), pow_one]
  exact congrArg _ (congrArg DiagramCategory.ofDiagram
    ((eq_identity_zero' _).trans (eq_identity_zero' _).symm))

/-- In `Rep(O_t)`, cup then cap is `t` (one closed loop; `dim [1] = t`).
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem BrauerCategory.cup_comp_cap :
    (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k t) ⟶ ⟨2⟩) ≫
      (DiagramCategory.ofDiagram ⊤ : (⟨2⟩ : BrauerCategory k t) ⟶ ⟨0⟩) =
      t • 𝟙 _ := by
  rw [DiagramCategory.ofDiagram_comp_ofDiagram _ _ top_zero_two_isBrauer
    (by rw [top_eq_ker]; unfold IsBrauer; simp only [Setoid.ker_def]; decide),
    loops_top_top_closed' (0 : Fin 2), pow_one]
  exact congrArg _ (congrArg DiagramCategory.ofDiagram
    ((eq_identity_zero' _).trans (eq_identity_zero' _).symm))

/-- In `Rep(O_t)`, the cup followed by the crossing is the cup (`V ⊗ V → V ⊗ V` fixes `coev`).
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem BrauerCategory.cup_comp_swap :
    (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k t) ⟶ ⟨2⟩) ≫
      (DiagramCategory.ofDiagram swap : (⟨2⟩ : BrauerCategory k t) ⟶ ⟨2⟩) =
      DiagramCategory.ofDiagram ⊤ := by
  rw [DiagramCategory.ofDiagram_comp_ofDiagram _ _ top_zero_two_isBrauer swap_isBrauer,
    top_comp_swap.1, top_comp_swap.2, pow_zero, one_smul]

/-- `Hom([0], [1]) = 0` in `Rep(O_t)`: one point admits no matching.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem BrauerCategory.hom_zero_one (f : (⟨0⟩ : BrauerCategory k t) ⟶ ⟨1⟩) : f = 0 := by
  apply Finsupp.ext
  rintro ⟨p, hp⟩
  exfalso
  obtain ⟨y, hy, -, -⟩ := hp (Sum.inr ⟨0, Nat.zero_lt_one⟩)
  rcases y with y | y
  · exact y.elim0
  · exact hy (congrArg Sum.inr (Fin.ext (by have := y.isLt; dsimp at this ⊢; omega)))

/-- `Hom([1, 0], [0, 1]) = Hom(V, V*) = 0` in `Rep(GL_t)`: the strand would join two tails.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.hom_vector_dual
    (f : (⟨(1, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(0, 1)⟩) : f = 0 := by
  apply Finsupp.ext
  rintro ⟨p, hb, hs⟩
  exfalso
  have key : ∀ z : Fin (1 + 0) ⊕ Fin (0 + 1), walledSide 1 0
      (Sum.inl ⟨0, by decide⟩ : Fin (1 + 0) ⊕ Fin (0 + 1)) = walledSide 1 0 z := by decide
  obtain ⟨y, hy, hxy, -⟩ := hb (Sum.inl ⟨0, Nat.zero_lt_one⟩)
  exact hs _ _ hxy (fun h => hy h.symm) (key y)

/-- `coev_V ∘ ev_V` is a nonzero element of `B_{1,1}(t)` (a basis diagram).
Catalogue: qt-def-walled-brauer-algebra. -/
theorem WalledBrauerAlgebra.capCup_apply :
    DFunLike.coe (F := {p : PartitionDiagram (1 + 1) (1 + 1) // p.IsWalled 1 1} →₀ k)
      (DiagramCategory.ofDiagram capCup : WalledBrauerAlgebra k t 1 1) ⟨capCup, capCup_isWalled⟩
      = 1 :=
  Finsupp.subtypeDomain_apply.trans Finsupp.single_eq_same

/-- The unit of `B_{1,1}(t)` is the through-strand diagram with coefficient `1`.
Catalogue: qt-def-walled-brauer-algebra. -/
theorem WalledBrauerAlgebra.one_apply :
    DFunLike.coe (F := {p : PartitionDiagram (1 + 1) (1 + 1) // p.IsWalled 1 1} →₀ k)
      (𝟙 _ : WalledBrauerAlgebra k t 1 1) ⟨identity 2, identity_two_isWalled⟩ = 1 :=
  Finsupp.subtypeDomain_apply.trans Finsupp.single_eq_same

/-- `A² = t A` in `B_{1,1}(t)` for `A = coev_V ∘ ev_V` (EGNO: `A² = nA` in `Rep(GL_n)`).
Catalogue: qt-def-walled-brauer-algebra. -/
theorem WalledBrauerAlgebra.capCup_sq :
    (DiagramCategory.ofDiagram capCup : WalledBrauerAlgebra k t 1 1) ≫
      (DiagramCategory.ofDiagram capCup : WalledBrauerAlgebra k t 1 1) =
      t • (DiagramCategory.ofDiagram capCup : WalledBrauerAlgebra k t 1 1) := by
  rw [DiagramCategory.ofDiagram_comp_ofDiagram _ _ capCup_isWalled capCup_isWalled,
    capCup_comp_capCup, capCup_loops_capCup, pow_one]

/-- The braiding of `[1, 0]` with `[1, 0]` in pre-Karoubian `Rep(GL_t)` is the crossing.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.braiding_vector_vector :
    WalledBrauerCategory.braiding (k := k) (t := t) ⟨(1, 0)⟩ ⟨(1, 0)⟩ =
      (DiagramCategory.ofDiagram swap :
        (⟨(2, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(2, 0)⟩) :=
  congrArg DiagramCategory.ofDiagram walledBraid_one_zero

/-- The braiding of `[1]` with `[1]` in pre-Karoubian `Rep(O_t)` is the crossing.
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem BrauerCategory.braiding_one_one :
    BrauerCategory.braiding (k := k) (t := t) ⟨1⟩ ⟨1⟩ =
      (DiagramCategory.ofDiagram swap : (⟨2⟩ : BrauerCategory k t) ⟶ ⟨2⟩) :=
  congrArg DiagramCategory.ofDiagram classical_braid_one_one

/-- `cup ⊗ 1_V : [1, 0] → [2, 1]` in pre-Karoubian `Rep(GL_t)` is the walled diagram
`{in 0, out 1}, {out 0, out 2}`: the tensor product reorders `[1, 1] ⊗ [1, 0]` into `[2, 1]`
(plain juxtaposition would join the input `V` to the output `V*`, two tails).
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.tensorHom_cup_id :
    WalledBrauerCategory.tensorHom
      (DiagramCategory.ofDiagram ⊤ : (⟨(0, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(1, 1)⟩)
      (𝟙 (⟨(1, 0)⟩ : WalledBrauerCategory k t)) = DiagramCategory.ofDiagram walledCupId := by
  have h₁ := DiagramCategory.mapDomain_ofDiagram
    (X := (⟨(0, 0)⟩ : WalledBrauerCategory k t)) (Y := ⟨(1, 1)⟩) _ cup_isWalled
  have h₂ := DiagramCategory.mapDomain_ofDiagram
    (X := (⟨(1, 0)⟩ : WalledBrauerCategory k t)) (Y := ⟨(1, 0)⟩) _ identity_one_isWalled
  unfold WalledBrauerCategory.tensorHom
  rw [h₁, show Finsupp.mapDomain Subtype.val (𝟙 (⟨(1, 0)⟩ : WalledBrauerCategory k t)) =
    Finsupp.single (identity (1 + 0)) 1 from h₂, Finsupp.sum_single_index (by
      simp only [Finsupp.sum_single_index, zero_mul, Finsupp.single_zero]),
    Finsupp.sum_single_index (by simp only [mul_zero, Finsupp.single_zero]), mul_one]
  have h : walledTensor (a₁ := 0) (b₁ := 0) (c₁ := 1) (d₁ := 1) (a₂ := 1) (b₂ := 0) (c₂ := 1)
      (d₂ := 0) ⊤ (identity (1 + 0)) = walledCupId := by
    rw [top_eq_ker]
    apply Setoid.ext
    unfold walledTensor PartitionDiagram.tensor walledShuffle identity walledCupId
    simp only [Setoid.comap_rel, Setoid.ker_def, sum_map_mk_ker_eq_iff]
    decide
  rw [h]
  rfl

/-- `cup ⊗ 1_V ≠ 0` in pre-Karoubian `Rep(GL_t)` (over a nontrivial ring).
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.tensorHom_cup_id_ne_zero [Nontrivial k] :
    WalledBrauerCategory.tensorHom
      (DiagramCategory.ofDiagram ⊤ : (⟨(0, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(1, 1)⟩)
      (𝟙 (⟨(1, 0)⟩ : WalledBrauerCategory k t)) ≠ 0 := by
  rw [WalledBrauerCategory.tensorHom_cup_id]
  intro h
  have := congrArg (fun f : {p : PartitionDiagram (0 + 1 + (0 + 0)) (1 + 1 + (1 + 0)) //
    p.IsWalled (0 + 1) (1 + 1)} →₀ k => f ⟨walledCupId, walledCupId_isWalled⟩) h
  simp only [DiagramCategory.ofDiagram, Finsupp.subtypeDomain_apply, Finsupp.single_eq_same,
    Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at this

/-- The braiding of `[1, 0]` with `[0, 1]` in pre-Karoubian `Rep(GL_t)` is `𝟙 [1, 1]`: the
walled block swap exchanges the (empty) `V*`-block of `[1, 0]` with the `V`-block of `[0, 1]`.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem WalledBrauerCategory.braiding_vector_dual :
    WalledBrauerCategory.braiding (k := k) (t := t) ⟨(1, 0)⟩ ⟨(0, 1)⟩ =
      𝟙 (⟨(1, 1)⟩ : WalledBrauerCategory k t) :=
  congrArg DiagramCategory.ofDiagram walledBraid_one_zero_zero_one

/-- `1_[1] ⊗ 1_[1] = 1_[2]` in pre-Karoubian `Rep(O_t)` (juxtaposition of two strands).
Catalogue: qt-def-deligne-category-of-the-orthogonal-group. -/
theorem BrauerCategory.tensorHom_id_id :
    BrauerCategory.tensorHom (𝟙 (⟨1⟩ : BrauerCategory k t)) (𝟙 (⟨1⟩ : BrauerCategory k t)) =
      𝟙 (⟨1 + 1⟩ : BrauerCategory k t) := by
  have h := DiagramCategory.mapDomain_ofDiagram
    (X := (⟨1⟩ : BrauerCategory k t)) (Y := ⟨1⟩) _ identity_one_isBrauer
  unfold BrauerCategory.tensorHom
  rw [show Finsupp.mapDomain Subtype.val (𝟙 (⟨1⟩ : BrauerCategory k t)) =
    Finsupp.single (identity 1) 1 from h, Finsupp.sum_single_index (by
      simp only [Finsupp.sum_single_index, zero_mul, Finsupp.single_zero]),
    Finsupp.sum_single_index (by simp only [mul_zero, Finsupp.single_zero]),
    tensor_identity_one_self, mul_one]
  rfl

end Diagrams

section YoungSymmetrizer

/-- The one-row Young diagram `(2)`. -/
def rowTwo : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)

/-- The one-column Young diagram `(1, 1)`. -/
def colTwo : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)

/-- `(2)` has two cells. -/
theorem card_rowTwo : Fintype.card rowTwo.cells = 2 := by decide

/-- `(1, 1)` has two cells. -/
theorem card_colTwo : Fintype.card colTwo.cells = 2 := by decide

/-- A sum over `S_2`. -/
theorem sum_perm_two {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : N = 2)
    (f : Equiv.Perm (Fin N) → M) :
    ∑ p, f p = f 1 + f (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
  subst hN
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  rfl

/-- For a one-row diagram every permutation keeps rows and only `1` keeps columns. -/
theorem youngSymmetrizer_of_row {k : Type*} [CommRing k] {ν : YoungDiagram}
    (h : ∀ x ∈ ν.cells, x.1 = 0) : youngSymmetrizer k ν = ∑ p, Finsupp.single p 1 := by
  have hc : ∀ i, ((Fintype.equivFin ν.cells).symm i).1.1 = 0 := fun i => h _ (Subtype.prop _)
  unfold youngSymmetrizer
  simp only
  rw [Finset.filter_true_of_mem fun p _ i => (hc _).trans (hc _).symm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single_of_mem 1 (by
    simp only [Finset.mem_filter, Finset.mem_univ, Equiv.Perm.coe_one, id_eq, implies_true,
      and_self])]
  · simp only [mul_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  · intro q hq hq1
    exact absurd (Equiv.ext fun i => (Fintype.equivFin ν.cells).symm.injective
      (Subtype.ext (Prod.ext ((hc _).trans (hc _).symm) ((Finset.mem_filter.1 hq).2 i)))) hq1

/-- For a one-column diagram only `1` keeps rows and every permutation keeps columns. -/
theorem youngSymmetrizer_of_col {k : Type*} [CommRing k] {ν : YoungDiagram}
    (h : ∀ x ∈ ν.cells, x.2 = 0) :
    youngSymmetrizer k ν = ∑ q, Finsupp.single q ((Equiv.Perm.sign q : ℤ) : k) := by
  have hc : ∀ i, ((Fintype.equivFin ν.cells).symm i).1.2 = 0 := fun i => h _ (Subtype.prop _)
  unfold youngSymmetrizer
  simp only
  rw [Finset.filter_true_of_mem (s := Finset.univ) (p := fun q : Equiv.Perm _ => ∀ i, _ = _)
    fun q _ i => (hc _).trans (hc _).symm]
  rw [Finset.sum_eq_single_of_mem 1 (by
    simp only [Finset.mem_filter, Finset.mem_univ, Equiv.Perm.coe_one, id_eq, implies_true,
      and_self])]
  · simp only [one_mul]
  · intro p hp hp1
    exact absurd (Equiv.ext fun i => (Fintype.equivFin ν.cells).symm.injective
      (Subtype.ext (Prod.ext ((Finset.mem_filter.1 hp).2 i) ((hc _).trans (hc _).symm)))) hp1

variable {k : Type*} [CommRing k]

/-- The Young symmetriser of the row `(2)` is `1 + τ` (the symmetriser of `S_2`).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
theorem youngSymmetrizer_rowTwo :
    youngSymmetrizer k rowTwo = Finsupp.single 1 1 + Finsupp.single
      (Equiv.swap ⟨0, by rw [card_rowTwo]; omega⟩ ⟨1, by rw [card_rowTwo]; omega⟩) 1 := by
  rw [youngSymmetrizer_of_row fun x hx => by
      obtain ⟨h, -⟩ := YoungDiagram.mem_ofRowLens.1 hx
      simpa only [List.length_cons, List.length_nil, zero_add, Order.lt_one_iff] using h,
    sum_perm_two card_rowTwo]

/-- The Young symmetriser of the column `(1, 1)` is `1 - τ` (the antisymmetriser of `S_2`).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
theorem youngSymmetrizer_colTwo :
    youngSymmetrizer k colTwo = Finsupp.single 1 1 - Finsupp.single
      (Equiv.swap ⟨0, by rw [card_colTwo]; omega⟩ ⟨1, by rw [card_colTwo]; omega⟩) 1 := by
  rw [youngSymmetrizer_of_col fun x hx => by
      obtain ⟨h, h'⟩ := YoungDiagram.mem_ofRowLens.1 hx
      have : x.1 = 0 ∨ x.1 = 1 := by
        simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
          Order.lt_two_iff] at h
        omega
      rcases this with e | e <;>
        simp only [e, List.getElem_cons_zero, List.getElem_cons_succ, Order.lt_one_iff] at h' <;>
        omega,
    sum_perm_two card_colTwo, Equiv.Perm.sign_swap (by
      simp only [ne_eq, Fin.ext_iff, zero_ne_one, not_false_eq_true])]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Units.val_neg, Int.reduceNeg,
    Int.cast_neg, Finsupp.single_neg, sub_eq_add_neg]

end YoungSymmetrizer

section Deligne

open Limits ZeroObject

variable {k : Type*} [Field k] {t : k}

/-- `dim [r, s] = t^{r+s}` at `[1, 0]`: `ev_V ∘ β ∘ coev_V = t` in `Rep(GL_t)`.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem DeligneCategory.GeneralLinear.dim_V (R : DeligneCategory.GeneralLinear k t) :
    η_ R.V (R.V)ᘁ ≫ (β_ R.V (R.V)ᘁ).hom ≫ ε_ R.V (R.V)ᘁ = t • 𝟙 (𝟙_ R.D) := by
  have h := R.hom_comp
    (DiagramCategory.ofDiagram ⊤ : (⟨(0, 0)⟩ : WalledBrauerCategory k t) ⟶ ⟨(1, 1)⟩)
    (DiagramCategory.ofDiagram ⊤ : (⟨(1, 1)⟩ : WalledBrauerCategory k t) ⟶ ⟨(0, 0)⟩)
  rw [WalledBrauerCategory.cup_comp_cap, LinearEquiv.map_smul, R.hom_id,
    ← R.coevaluation_hom, ← R.evaluation_hom] at h
  have h' : (λ_ (𝟙_ R.D)).inv ≫ (((λ_ (𝟙_ R.D)).hom ≫ η_ R.V (R.V)ᘁ ≫
      ((ρ_ R.V).inv ⊗ₘ (ρ_ (R.V)ᘁ).inv)) ≫ (((ρ_ R.V).hom ⊗ₘ (ρ_ (R.V)ᘁ).hom) ≫
      (β_ R.V (R.V)ᘁ).hom ≫ ε_ R.V (R.V)ᘁ ≫ (λ_ (𝟙_ R.D)).inv)) ≫
      (λ_ (𝟙_ R.D)).hom =
      (λ_ (𝟙_ R.D)).inv ≫ (t • 𝟙 (𝟙_ R.D ⊗ 𝟙_ R.D)) ≫ (λ_ (𝟙_ R.D)).hom :=
    congrArg (fun f => (λ_ (𝟙_ R.D)).inv ≫ f ≫ (λ_ (𝟙_ R.D)).hom) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, id_tensorHom_id, Category.id_comp, Category.comp_id, Linear.smul_comp,
    Linear.comp_smul] using h'

/-- `hom` sends `s₁ ∈ End([3, 0])` (crossing of the first two `V` strands) to `β_{V,V} ▷ V`.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
theorem DeligneCategory.GeneralLinear.hom_s1 (R : DeligneCategory.GeneralLinear k t) :
    R.hom ⟨(3, 0)⟩ ⟨(3, 0)⟩ (DiagramCategory.ofDiagram (ofPerm (Equiv.swap 0 1))) =
      (ρ_ _).hom ≫ (α_ R.V R.V (tensorPow R.V 1)).inv ≫
        ((β_ R.V R.V).hom ▷ tensorPow R.V 1) ≫ (α_ R.V R.V (tensorPow R.V 1)).hom ≫
        (ρ_ _).inv := by
  refine (R.braiding_whiskerRight_hom 1 0).trans ?_
  exact (MonoidalCategory.whiskerRight_id _).trans (by simp only [Category.assoc])

variable {δ ε : k}

/-- In a Brauer-type Deligne category, `ev ∘ β ∘ coev = ε δ`. -/
theorem DeligneCategory.OfBrauer.dim_V (R : DeligneCategory.OfBrauer k δ ε) :
    η_ R.V R.V ≫ (β_ R.V R.V).hom ≫ ε_ R.V R.V = (ε * δ) • 𝟙 (𝟙_ R.D) := by
  have h1 := R.hom_comp
    (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)
    (DiagramCategory.ofDiagram swap : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)
  rw [BrauerCategory.cup_comp_swap] at h1
  have h2 := R.hom_comp
    (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)
    (DiagramCategory.ofDiagram ⊤ : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨0⟩)
  rw [BrauerCategory.cup_comp_cap, LinearEquiv.map_smul, R.hom_id] at h2
  have h3 : (R.hom _ _
      (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) ≫
      (ε • R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram swap))) ≫
      R.hom _ _ (DiagramCategory.ofDiagram ⊤ : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨0⟩) =
      (ε * δ) • 𝟙 _ := by
    rw [Linear.comp_smul, Linear.smul_comp, h1, h2, smul_smul]
  rw [← R.braiding_hom, ← R.coevaluation_hom, ← R.evaluation_hom] at h3
  refine Eq.trans ?_ h3
  change _ = ((η_ R.V R.V ≫ R.V ◁ (ρ_ R.V).inv) ≫
    (R.V ◁ (ρ_ R.V).hom ≫ (β_ R.V R.V).hom ≫ R.V ◁ (ρ_ R.V).inv)) ≫
    (R.V ◁ (ρ_ R.V).hom ≫ ε_ R.V R.V)
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]

/-- In a Brauer-type Deligne category the closed loop `ev ∘ coev` is `δ`. -/
theorem DeligneCategory.OfBrauer.loop (R : DeligneCategory.OfBrauer k δ ε) :
    η_ R.V R.V ≫ ε_ R.V R.V = δ • 𝟙 (𝟙_ R.D) := by
  have h2 := R.hom_comp
    (DiagramCategory.ofDiagram ⊤ : (⟨0⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)
    (DiagramCategory.ofDiagram ⊤ : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨0⟩)
  rw [BrauerCategory.cup_comp_cap, LinearEquiv.map_smul, R.hom_id, ← R.coevaluation_hom,
    ← R.evaluation_hom] at h2
  refine Eq.trans ?_ h2
  change _ = (η_ R.V R.V ≫ R.V ◁ (ρ_ R.V).inv) ≫ (R.V ◁ (ρ_ R.V).hom ≫ ε_ R.V R.V)
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]

/-- `dim [r] = t^r` at `r = 1`: `ev ∘ β ∘ coev = t` in `Rep(O_t)`.
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
theorem DeligneCategory.Orthogonal.dim_V (R : DeligneCategory.Orthogonal k t) :
    η_ R.V R.V ≫ (β_ R.V R.V).hom ≫ ε_ R.V R.V = t • 𝟙 (𝟙_ R.D) := by
  rw [DeligneCategory.OfBrauer.dim_V, one_mul]

/-- `dim V = 2t` in `Rep(Sp_{2t})` (`dim kⁿ = 2n` for `Sp_{2n}`).
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
theorem DeligneCategory.Symplectic.dim_V (R : DeligneCategory.Symplectic k t) :
    η_ R.V R.V ≫ (β_ R.V R.V).hom ≫ ε_ R.V R.V = (2 * t) • 𝟙 (𝟙_ R.D) := by
  rw [DeligneCategory.OfBrauer.dim_V, neg_one_mul, neg_neg]

/-- The closed loop of `Rep(Sp_{2t})` is `-2t` (the skew form: `ω(e_i, f_i) = 1 = -ω(f_i, e_i)`).
Catalogue: qt-def-deligne-categories-rep-ot-rep-sp2t. -/
theorem DeligneCategory.Symplectic.loop (R : DeligneCategory.Symplectic k t) :
    η_ R.V R.V ≫ ε_ R.V R.V = (-(2 * t)) • 𝟙 (𝟙_ R.D) :=
  DeligneCategory.OfBrauer.loop R

/-- The zero object is no `X_{ν,μ}` (simple objects are nonzero).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
theorem DeligneCategory.GeneralLinear.not_isSimpleLabel_zero
    (R : DeligneCategory.GeneralLinear k t) [HasZeroObject R.D] (ν μ : YoungDiagram) :
    ¬ R.IsSimpleLabel 0 ν μ := fun h => by
  have := h.1
  exact zero_not_simple R.D

/-- `X_{ν,μ}` does not also carry a label `(ν', μ')` with `|ν'| < |ν|` (labels are minimal).
Catalogue: qt-def-simple-objects-x-of-rep-glt. -/
theorem DeligneCategory.GeneralLinear.IsSimpleLabel.not_lt
    {R : DeligneCategory.GeneralLinear k t} {X : R.D} {ν μ ν' μ' : YoungDiagram}
    (h : R.IsSimpleLabel X ν μ) (h' : R.IsSimpleLabel X ν' μ') :
    ¬ ν'.cells.card < ν.cells.card :=
  fun hlt => h.2.2 ν' μ' hlt h'.2.1

/-- The zero object is no `X_ν` of `Rep(O_t)`.
Catalogue: qt-def-simple-objects-x-of-rep-ot. -/
theorem DeligneCategory.Orthogonal.not_isSimpleLabel_zero (R : DeligneCategory.Orthogonal k t)
    [HasZeroObject R.D] (ν : YoungDiagram) : ¬ R.IsSimpleLabel 0 ν := fun h => by
  have := h.1
  exact zero_not_simple R.D

/-- `X_ν` of `Rep(O_t)` carries no label `ν'` with `|ν'| < |ν|`.
Catalogue: qt-def-simple-objects-x-of-rep-ot. -/
theorem DeligneCategory.Orthogonal.IsSimpleLabel.not_lt
    {R : DeligneCategory.Orthogonal k t} {X : R.D} {ν ν' : YoungDiagram}
    (h : R.IsSimpleLabel X ν) (h' : R.IsSimpleLabel X ν') : ¬ ν'.cells.card < ν.cells.card :=
  fun hlt => h.2.2 ν' hlt h'.2.1

end Deligne

section Classical

/-- `Rep(GL_n)` is idempotent complete (the Karoubian envelope was taken).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
theorem repGeneralLinearGroup_isIdempotentComplete (k : Type) [Field k] (n : ℕ) :
    IsIdempotentComplete (RepGeneralLinearGroup k n) := inferInstance

/-- `Rep(GL_n)` has finite biproducts (the additive completion was taken).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
theorem repGeneralLinearGroup_hasFiniteBiproducts (k : Type) [Field k] (n : ℕ) :
    Limits.HasFiniteBiproducts (RepGeneralLinearGroup k n) :=
  Idempotents.Karoubi.karoubi_hasFiniteBiproducts

/-- `Rep(O_n)` is idempotent complete.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-on. -/
theorem repOrthogonalGroup_isIdempotentComplete (k : Type) [Field k] (n : ℕ) :
    IsIdempotentComplete (RepOrthogonalGroup k n) := inferInstance

/-- `Rep(O_n)` has finite biproducts.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-on. -/
theorem repOrthogonalGroup_hasFiniteBiproducts (k : Type) [Field k] (n : ℕ) :
    Limits.HasFiniteBiproducts (RepOrthogonalGroup k n) :=
  Idempotents.Karoubi.karoubi_hasFiniteBiproducts

/-- Matrices act on `kⁿ` by `M v = M *ᵥ v` (not by the transpose).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
theorem Matrix.vecRep_apply (k : Type) [Field k] (n : ℕ) (M : Matrix (Fin n) (Fin n) k)
    (v : Fin n → k) : Matrix.vecRep k n M v = M.mulVec v :=
  Matrix.toLinAlgEquiv'_apply M v

open scoped TensorProduct in
/-- `g ∈ GL_n` acts on the `V*` factor of `[0, 1] = 𝟙 ⊗ (V* ⊗ 𝟙)` by
`f ↦ f ∘ g⁻¹`.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-gln. -/
theorem glMixedTensor_zero_one_ρ (k : Type) [Field k] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) k) (f : Module.Dual k (Fin n → k)) :
    (glMixedTensor k n (0, 1)).ρ g ((1 : k) ⊗ₜ[k] (f ⊗ₜ[k] (1 : k))) =
      (1 : k) ⊗ₜ[k]
        ((f ∘ₗ Matrix.toLin' (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k).1) ⊗ₜ[k]
          (1 : k)) :=
  rfl

/-- `O_n(k)` acting on `V = kⁿ` preserves the dot product (`Aᵀ A = 1`).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-on. -/
theorem orthogonalVecRep_dotProduct (k : Type) [Field k] (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin n) k) (v w : Fin n → k) :
    dotProduct ((orthogonalVecRep k n).ρ A v) ((orthogonalVecRep k n).ρ A w) =
      dotProduct v w := by
  change dotProduct (A.1.mulVec v) (A.1.mulVec w) = dotProduct v w
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) k).1 A.2, Matrix.vecMul_one]

end Classical

section Inhabitant

/-- The tautological object `V = [1, 0]` of pre-Karoubian `Rep(GL_t)` over `ℚ` at `t = 1/2`
(`Hom` spanned by walled Brauer diagrams, `t` per closed loop). The type is
`WalledBrauerCategory ℚ (1 / 2)` unfolded to its `DiagramCategory`.
See more: EGNO, Tensor categories, §9.12.2, unnumbered.
Catalogue: qt-def-deligne-category-of-the-general-linear-group. -/
def WalledBrauerCategory.vectorObj :
    DiagramCategory ℚ (1 / 2 : ℚ) (fun X : ℕ × ℕ => X.1 + X.2) fun X Y p =>
      p.IsWalled X.1 Y.1 :=
  ⟨(1, 0)⟩

/-- `vectorObj` is the object `[1, 0]` of `WalledBrauerCategory ℚ (1 / 2)`. -/
theorem WalledBrauerCategory.vectorObj_as :
    (WalledBrauerCategory.vectorObj : WalledBrauerCategory ℚ (1 / 2)).as = (1, 0) := rfl

end Inhabitant

end CategoryTheory

namespace ComplementaryLemmas

universe w u

open CategoryTheory MonoidalCategory PartitionDiagram Limits

section SchurSummand

variable {k : Type w} [Field k] {δ ε : k}

/-- Two points have one perfect matching. -/
theorem eq_top_of_isBrauer {n m : ℕ} (h : n + m = 2) {p : PartitionDiagram n m}
    (hp : p.IsBrauer) : p = ⊤ := by
  classical
  refine Setoid.ext fun x y => iff_of_true ?_ trivial
  obtain ⟨z, hz, hxz, -⟩ := hp x
  by_cases hxy : y = x
  · rw [hxy]
  · have hyz : y = z := by
      by_contra hyz
      have := Finset.card_le_univ {x, y, z}
      rw [Finset.card_eq_three.2 ⟨x, y, z, Ne.symm hxy, Ne.symm hz, hyz, rfl⟩, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin] at this
      omega
    rw [hyz]
    exact hxz

/-- The morphisms between `[n]` and `[m]`, `n + m = 2`, are the multiples of one diagram. -/
theorem exists_eq_smul_ofDiagram_top {n m : ℕ} (h : n + m = 2)
    (f : (⟨n⟩ : BrauerCategory k δ) ⟶ ⟨m⟩) : ∃ a : k, f = a • DiagramCategory.ofDiagram ⊤ := by
  classical
  by_cases hp : (⊤ : PartitionDiagram n m).IsBrauer
  · refine ⟨(show {p : PartitionDiagram n m // p.IsBrauer} →₀ k from f) ⟨⊤, hp⟩, Finsupp.ext ?_⟩
    rintro ⟨q, hq⟩
    obtain rfl := eq_top_of_isBrauer h hq
    change _ = _ * (Finsupp.single (⊤ : PartitionDiagram n m) (1 : k)) ⊤
    rw [Finsupp.single_eq_same, mul_one]
  · refine ⟨0, Finsupp.ext ?_⟩
    rintro ⟨q, hq⟩
    obtain rfl := eq_top_of_isBrauer h hq
    exact absurd hq hp

/-- The diagram of the transposition of two letters is the crossing. -/
theorem ofPerm_swap_two : ofPerm (Equiv.swap (0 : Fin 2) 1) = PartitionDiagram.swap := by
  refine Setoid.ext fun x y => ?_
  rw [ofPerm, PartitionDiagram.swap, Setoid.ker_def, Setoid.ker_def]
  revert x y
  decide

/-- The identity of the unit object is not zero. -/
theorem id_tensorUnit_ne_zero (R : DeligneCategory.OfBrauer.{w, u} k δ ε) : 𝟙 (𝟙_ R.D) ≠ 0 := by
  intro h
  have h₁ : R.hom ⟨0⟩ ⟨0⟩ (𝟙 _) = R.hom ⟨0⟩ ⟨0⟩ 0 := by
    rw [R.hom_id, map_zero]
    exact h
  have h₂ := (R.hom ⟨0⟩ ⟨0⟩).injective h₁
  have h₃ := congrArg (fun f : {p : PartitionDiagram 0 0 // p.IsBrauer} →₀ k =>
    f ⟨PartitionDiagram.identity 0, fun x => x.elim Fin.elim0 Fin.elim0⟩) h₂
  change (Finsupp.single (PartitionDiagram.identity 0) (1 : k)) (PartitionDiagram.identity 0) = 0
    at h₃
  rw [Finsupp.single_eq_same] at h₃
  exact one_ne_zero h₃

/-- The element `1 + s τ` of the group algebra of the symmetric group on two letters, acting on
`V ⊗ V`: the identity and `ε s` times the crossing. -/
theorem sum_two_eq (s : k) :
    ((Finsupp.single 1 1 + Finsupp.single (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) s :
      Equiv.Perm (Fin 2) →₀ k).sum fun σ a => (if Equiv.Perm.sign σ = 1 then a else ε * a) •
        (DiagramCategory.ofDiagram (ofPerm σ) : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)) =
      𝟙 (⟨2⟩ : BrauerCategory k δ) +
        (ε * s) • (DiagramCategory.ofDiagram PartitionDiagram.swap :
          (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) := by
  rw [Finsupp.sum_add_index' (fun σ => by simp)
      (fun σ a b => by split_ifs <;> simp [add_smul, mul_add]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    show (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 from rfl,
    ofPerm_swap_two, if_pos Equiv.Perm.sign_one, one_smul, if_neg (by decide)]
  rfl

/-- For a diagram with two cells: the unit object is a summand of the image of `1 + s τ` exactly if
`(1 + ε s) δ ≠ 0`. -/
theorem exists_unit_summand_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) {N : ℕ} (hN : N = 2)
    (s : k) :
    (∃ (i : 𝟙_ R.D ⟶ tensorPow R.V N) (π : tensorPow R.V N ⟶ 𝟙_ R.D),
      i ≫ R.hom ⟨N⟩ ⟨N⟩ ((Finsupp.single 1 1 + Finsupp.single
        (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) s : Equiv.Perm (Fin N) →₀ k).sum fun σ a =>
        (if Equiv.Perm.sign σ = 1 then a else ε * a) • (DiagramCategory.ofDiagram (ofPerm σ) :
          (⟨N⟩ : BrauerCategory k δ) ⟶ ⟨N⟩)) ≫ π = 𝟙 _) ↔ (1 + ε * s) * δ ≠ 0 := by
  subst hN
  have hcup : R.hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤) ≫
      R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) =
      R.hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤) := by
    rw [R.hom_comp, BrauerCategory.cup_comp_swap]
  have hcap : R.hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤) ≫
      R.hom ⟨2⟩ ⟨0⟩ (DiagramCategory.ofDiagram ⊤) = δ • 𝟙 _ := by
    rw [R.hom_comp, BrauerCategory.cup_comp_cap, LinearEquiv.map_smul, R.hom_id]
  have key (a b : k) : (a • R.hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤)) ≫
      (𝟙 _ + (ε * s) • R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap)) ≫
      (b • R.hom ⟨2⟩ ⟨0⟩ (DiagramCategory.ofDiagram ⊤)) =
        (a * b * ((1 + ε * s) * δ)) • 𝟙 (tensorPow R.V 0) := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, Linear.smul_comp,
      Linear.comp_smul, reassoc_of% hcup, hcap, smul_smul, ← add_smul]
    exact congrArg (· • 𝟙 (tensorPow R.V 0)) (by ring)
  rw [sum_two_eq, map_add, LinearEquiv.map_smul, R.hom_id]
  constructor
  · rintro ⟨i, π, h⟩ h0
    obtain ⟨f, rfl⟩ := (R.hom ⟨0⟩ ⟨2⟩).surjective i
    obtain ⟨g, rfl⟩ := (R.hom ⟨2⟩ ⟨0⟩).surjective π
    obtain ⟨a, rfl⟩ := exists_eq_smul_ofDiagram_top rfl f
    obtain ⟨b, rfl⟩ := exists_eq_smul_ofDiagram_top rfl g
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul] at h
    refine id_tensorUnit_ne_zero R (h.symm.trans ((key a b).trans ?_))
    rw [h0, mul_zero, zero_smul]
    rfl
  · intro h0
    refine ⟨((1 + ε * s) * δ)⁻¹ • R.hom ⟨0⟩ ⟨2⟩ (DiagramCategory.ofDiagram ⊤),
      (1 : k) • R.hom ⟨2⟩ ⟨0⟩ (DiagramCategory.ofDiagram ⊤), (key _ _).trans ?_⟩
    rw [mul_one, inv_mul_cancel₀ h0, one_smul]
    rfl

/-- The retracts of the image of `1 + s b`, for an involution `b` and a sign `s`, are the retracts
on which `b` is `s`. -/
theorem exists_retract_iff {D : Type*} [Category* D] [Preadditive D] [Linear k D] {X T W : D}
    (h2 : (2 : k) ≠ 0) {s : k} (hs : s * s = 1) (e : T ≅ W) (b : W ⟶ W) (hb : b ≫ b = 𝟙 W) :
    (∃ (i : X ⟶ T) (π : T ⟶ X), i ≫ (𝟙 T + s • (e.hom ≫ b ≫ e.inv)) ≫ π = 𝟙 X) ↔
      ∃ (i : X ⟶ W) (π : W ⟶ X), i ≫ π = 𝟙 X ∧ i ≫ b = s • i := by
  constructor
  · rintro ⟨i, π, h⟩
    refine ⟨i ≫ e.hom ≫ (𝟙 W + s • b), e.inv ≫ π, Eq.trans ?_ h, ?_⟩
    · simp
    · simp [hb, smul_smul, hs, add_comm]
  · rintro ⟨i, π, h, hi⟩
    refine ⟨i ≫ e.inv, (2⁻¹ : k) • (e.hom ≫ π), ?_⟩
    have key : (i ≫ e.inv) ≫ (𝟙 T + s • (e.hom ≫ b ≫ e.inv)) ≫ e.hom ≫ π = (2 : k) • 𝟙 X := by
      simp [reassoc_of% hi, smul_smul, hs, h, two_smul]
    rw [Linear.comp_smul, Linear.comp_smul, key, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- For a diagram with two cells: an object is a summand of the image of `1 + s τ`, `s² = 1`,
exactly if it is a retract of `V ⊗ V` on which the symmetry of the category is `s`. -/
theorem exists_summand_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (h2 : (2 : k) ≠ 0)
    (X : R.D) {N : ℕ} (hN : N = 2) {s : k} (hs : s * s = 1) :
    (∃ (i : X ⟶ tensorPow R.V N) (π : tensorPow R.V N ⟶ X),
      i ≫ R.hom ⟨N⟩ ⟨N⟩ ((Finsupp.single 1 1 + Finsupp.single
        (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) s : Equiv.Perm (Fin N) →₀ k).sum fun σ a =>
        (if Equiv.Perm.sign σ = 1 then a else ε * a) • (DiagramCategory.ofDiagram (ofPerm σ) :
          (⟨N⟩ : BrauerCategory k δ) ⟶ ⟨N⟩)) ≫ π = 𝟙 _) ↔
      ∃ (i : X ⟶ R.V ⊗ R.V) (π : R.V ⊗ R.V ⟶ X),
        i ≫ π = 𝟙 X ∧ i ≫ (β_ R.V R.V).hom = s • i := by
  subst hN
  have hβ : R.hom ⟨2⟩ ⟨2⟩ ((ε * s) • (DiagramCategory.ofDiagram PartitionDiagram.swap :
      (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩)) =
      s • (R.V ◁ (ρ_ R.V).hom ≫ (β_ R.V R.V).hom ≫ R.V ◁ (ρ_ R.V).inv) := by
    rw [LinearEquiv.map_smul, mul_comm, mul_smul]
    exact congrArg (s • ·) R.braiding_hom.symm
  rw [sum_two_eq, map_add, hβ, R.hom_id]
  exact exists_retract_iff h2 hs (whiskerLeftIso R.V (ρ_ R.V)) _ (SymmetricCategory.symmetry _ _)

/-- The unit object is a summand of `S²V` exactly if `(1 + ε) δ ≠ 0`: in `Rep(O_t)` for `2 t ≠ 0`,
and never in `Rep(Sp_{2t})`, whose invariant form is skew. -/
theorem isSchurSummand_unit_rowTwo_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) :
    R.IsSchurSummand (𝟙_ R.D) rowTwo ↔ (1 + ε) * δ ≠ 0 := by
  rw [DeligneCategory.OfBrauer.IsSchurSummand, youngSymmetrizer_rowTwo]
  have h := exists_unit_summand_iff R card_rowTwo 1
  rwa [mul_one] at h

/-- The unit object is a summand of `Λ²V` exactly if `(1 - ε) δ ≠ 0`: never in `Rep(O_t)`, and in
`Rep(Sp_{2t})` for `4 t ≠ 0`. -/
theorem isSchurSummand_unit_colTwo_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) :
    R.IsSchurSummand (𝟙_ R.D) colTwo ↔ (1 - ε) * δ ≠ 0 := by
  rw [DeligneCategory.OfBrauer.IsSchurSummand, youngSymmetrizer_colTwo, sub_eq_add_neg,
    ← Finsupp.single_neg]
  have h := exists_unit_summand_iff R card_colTwo (-1)
  rwa [mul_neg_one, ← sub_eq_add_neg] at h

/-- For `2 ≠ 0`, the summands of `S²V` are the retracts of `V ⊗ V` on which the symmetry of the
category is the identity. -/
theorem isSchurSummand_rowTwo_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (h2 : (2 : k) ≠ 0)
    (X : R.D) : R.IsSchurSummand X rowTwo ↔ ∃ (i : X ⟶ R.V ⊗ R.V) (π : R.V ⊗ R.V ⟶ X),
      i ≫ π = 𝟙 X ∧ i ≫ (β_ R.V R.V).hom = i := by
  rw [DeligneCategory.OfBrauer.IsSchurSummand, youngSymmetrizer_rowTwo]
  simpa only [one_smul] using exists_summand_iff R h2 X card_rowTwo (s := 1) (one_mul 1)

/-- For `2 ≠ 0`, the summands of `Λ²V` are the retracts of `V ⊗ V` on which the symmetry of the
category is `-1`. -/
theorem isSchurSummand_colTwo_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (h2 : (2 : k) ≠ 0)
    (X : R.D) : R.IsSchurSummand X colTwo ↔ ∃ (i : X ⟶ R.V ⊗ R.V) (π : R.V ⊗ R.V ⟶ X),
      i ≫ π = 𝟙 X ∧ i ≫ (β_ R.V R.V).hom = -i := by
  rw [DeligneCategory.OfBrauer.IsSchurSummand, youngSymmetrizer_colTwo, sub_eq_add_neg,
    ← Finsupp.single_neg]
  simpa only [neg_smul, one_smul] using
    exists_summand_iff R h2 X card_colTwo (s := -1) (by rw [neg_mul_neg, one_mul])

/-- For a Young diagram with at most one cell the symmetriser is the identity. -/
theorem isSchurSummand_of_card_le_one (R : DeligneCategory.OfBrauer.{w, u} k δ ε) {ν : YoungDiagram}
    (h : ∀ x ∈ ν.cells, x.1 = 0) {N : ℕ} (hN : Fintype.card ν.cells = N) (hN1 : N ≤ 1) :
    R.IsSchurSummand (tensorPow R.V N) ν := by
  subst hN
  have : Subsingleton (Equiv.Perm (Fin (Fintype.card ν.cells))) :=
    have := Fin.subsingleton_iff_le_one.2 hN1
    inferInstance
  refine ⟨𝟙 _, 𝟙 _, ?_⟩
  rw [youngSymmetrizer_of_row h, Fintype.sum_subsingleton _ 1, Finsupp.sum_single_index (by simp),
    if_pos Equiv.Perm.sign_one, one_smul, Category.id_comp, Category.comp_id]
  exact R.hom_id _

/-- The unit object is the summand of `S^∅ V`. -/
theorem isSchurSummand_unit_bot (R : DeligneCategory.OfBrauer.{w, u} k δ ε) :
    R.IsSchurSummand (𝟙_ R.D) ⊥ :=
  isSchurSummand_of_card_le_one R (fun x hx => absurd hx (by simp)) (by simp) zero_le_one

/-- A simple unit object has the empty label, and no other. -/
theorem isSimpleLabel_unit_iff (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (ν : YoungDiagram) :
    R.IsSimpleLabel (𝟙_ R.D) ν ↔ Simple (𝟙_ R.D) ∧ ν = ⊥ := by
  constructor
  · rintro ⟨hs, -, h⟩
    refine ⟨hs, ?_⟩
    by_contra hν
    refine h ⊥ ?_ (isSchurSummand_unit_bot R)
    rw [YoungDiagram.cells_bot, Finset.card_empty, Finset.card_pos, Finset.nonempty_iff_ne_empty]
    exact fun h => hν (YoungDiagram.ext h)
  · rintro ⟨hs, rfl⟩
    exact ⟨hs, isSchurSummand_unit_bot R, fun ν' h => absurd h (by simp)⟩

/-- The Young symmetriser acts on the tensor powers of `V` through the symmetry of the category: a
permutation acts as the braids over it do. -/
theorem isSchurSummand_iff_braid (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (X : R.D)
    (ν : YoungDiagram) (b : Equiv.Perm (Fin (Fintype.card ν.cells)) →
      Braid.BraidGroup (Fintype.card ν.cells)) (hb : ∀ σ, Braid.BraidGroup.toPerm _ (b σ) = σ) :
    R.IsSchurSummand X ν ↔ ∃ (i : X ⟶ BraidRep.tensorPow R.V (Fintype.card ν.cells))
      (π : BraidRep.tensorPow R.V (Fintype.card ν.cells) ⟶ X),
      i ≫ ((youngSymmetrizer k ν).sum fun σ a => a • (BraidRep.rep R.V _ (b σ)).hom) ≫ π = 𝟙 X := by
  have h := BraidAction.tensorPow_eq R.V (Fintype.card ν.cells)
  have key : R.hom ⟨Fintype.card ν.cells⟩ ⟨Fintype.card ν.cells⟩
      ((youngSymmetrizer k ν).sum fun σ a => (if Equiv.Perm.sign σ = 1 then a else ε * a) •
        (DiagramCategory.ofDiagram (PartitionDiagram.ofPerm σ) :
          (⟨Fintype.card ν.cells⟩ : BrauerCategory k δ) ⟶ ⟨Fintype.card ν.cells⟩)) =
      eqToHom h ≫ ((youngSymmetrizer k ν).sum fun σ a => a • (BraidRep.rep R.V _ (b σ)).hom) ≫
        eqToHom h.symm := by
    rw [Finsupp.sum, Finsupp.sum, map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have := BraidAction.rep_eq R (b σ)
    rw [hb] at this
    rw [Linear.smul_comp, Linear.comp_smul, this, LinearEquiv.map_smul, smul_smul]
    congr 1
    split_ifs
    · rw [mul_one]
    · rw [mul_comm]
  rw [DeligneCategory.OfBrauer.IsSchurSummand, key]
  constructor
  · rintro ⟨i, π, hi⟩
    exact ⟨i ≫ eqToHom h, eqToHom h.symm ≫ π, by simpa only [Category.assoc] using hi⟩
  · rintro ⟨i, π, hi⟩
    refine ⟨i ≫ eqToHom h.symm, eqToHom h ≫ π, ?_⟩
    simpa using hi

/-- There is no non-zero morphism between tensor powers of different parity. -/
theorem hom_eq_zero_of_odd (R : DeligneCategory.OfBrauer.{w, u} k δ ε) {n m : ℕ} (h : Odd (n + m))
    (f : tensorPow R.V n ⟶ tensorPow R.V m) : f = 0 := by
  obtain ⟨g, rfl⟩ := (R.hom ⟨n⟩ ⟨m⟩).surjective f
  have : IsEmpty {p : PartitionDiagram n m // IsMatching p} := ⟨fun ⟨p, hp⟩ => by
    obtain ⟨f, hf, hne, -⟩ := hp.exists_partner
    have h₁ := Equiv.Perm.card_fixedPoints_modEq (f := (f : Fin n ⊕ Fin m → Fin n ⊕ Fin m))
      (p := 2) (n := 1) (by rw [pow_one]; exact congrArg (fun σ : Equiv.Perm _ => ⇑σ) hf)
    have : IsEmpty (Function.fixedPoints f) := ⟨fun x => hne x x.2⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_eq_zero] at h₁
    exact Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 ((Nat.modEq_zero_iff_dvd).1 h₁))⟩
  have hg : g = 0 := Subsingleton.elim (α := {p : PartitionDiagram n m // IsMatching p} →₀ k) _ _
  rw [hg, map_zero]

/-- Being a summand of `S^ν V` depends on the isomorphism class alone. -/
theorem isSchurSummand_of_iso (R : DeligneCategory.OfBrauer.{w, u} k δ ε) {X Y : R.D} (e : X ≅ Y)
    {ν : YoungDiagram} (h : R.IsSchurSummand X ν) : R.IsSchurSummand Y ν := by
  obtain ⟨i, π, h⟩ := h
  exact ⟨e.inv ≫ i, π ≫ e.hom, by
    rw [Category.assoc, ← Category.assoc _ π, ← Category.assoc i, ← Category.assoc i,
      Category.assoc i, h, Category.id_comp, e.inv_hom_id]⟩

/-- For a transcendental parameter the label of the unit object is the empty diagram. -/
theorem isSimpleLabel_unit (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (hδ : Transcendental ℤ δ)
    (ν : YoungDiagram) : R.IsSimpleLabel (𝟙_ R.D) ν ↔ ν = ⊥ :=
  (isSimpleLabel_unit_iff R ν).trans (and_iff_right (deligne_simple_unit R hδ))

/-- For a transcendental parameter the labels of `V` are the diagrams with one cell. -/
theorem isSimpleLabel_tautological (R : DeligneCategory.OfBrauer.{w, u} k δ ε)
    (hδ : Transcendental ℤ δ) (ν : YoungDiagram) : R.IsSimpleLabel R.V ν ↔ ν.cells.card = 1 := by
  have hs := deligne_simple_tautological R hδ
  have h0 (ν : YoungDiagram) (hν : ν.cells.card = 0) : ¬ R.IsSchurSummand R.V ν := by
    rintro ⟨i, π, h⟩
    refine id_nonzero R.V (h.symm.trans ?_)
    have hi : (ρ_ R.V).hom ≫ i = 0 :=
      hom_eq_zero_of_odd R (n := 1) (by rw [Fintype.card_coe, hν]; decide) _
    rw [← (ρ_ R.V).inv_hom_id_assoc i, hi, comp_zero, zero_comp]
  have h1 (ν : YoungDiagram) (hν : ν.cells.card = 1) : R.IsSchurSummand R.V ν := by
    refine isSchurSummand_of_iso R (ρ_ R.V) (isSchurSummand_of_card_le_one R (fun x hx => ?_)
      ((Fintype.card_coe _).trans hν) le_rfl)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hν
    have h₀ : (0, x.2) ∈ ν.cells := ν.isLowerSet (Prod.mk_le_mk.2 ⟨Nat.zero_le _, le_rfl⟩) hx
    rw [hy, Finset.mem_singleton] at hx h₀
    exact congrArg Prod.fst (hx.trans h₀.symm)
  constructor
  · rintro ⟨-, h, h'⟩
    by_contra hν
    have h2 : 1 < ν.cells.card := by
      have : ν.cells.card ≠ 0 := fun hν => h0 ν hν h
      omega
    exact h' (YoungDiagram.ofRowLens [1] (by decide)) (by exact h2) (h1 _ (by decide))
  · intro hν
    exact ⟨hs, h1 ν hν, fun ν' h => h0 ν' (by omega)⟩

/-- An object on which the crossing is `-1` is, for the endomorphisms of `V ⊗ V`, a line. -/
theorem exists_comp_eq_smul (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (h2 : (2 : k) ≠ 0) {X : R.D}
    {i : X ⟶ tensorPow R.V 2}
    (hi : i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = -i)
    (f : tensorPow R.V 2 ⟶ tensorPow R.V 2) : ∃ c : k, i ≫ f = c • i := by
  obtain ⟨a, rfl⟩ := (R.hom ⟨2⟩ ⟨2⟩).surjective f
  change {p : PartitionDiagram 2 2 // IsMatching p} →₀ k at a
  induction a using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, (congrArg (i ≫ ·) (map_zero (R.hom ⟨2⟩ ⟨2⟩))).trans ?_⟩
    rw [comp_zero, zero_smul]
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine ⟨c + d, (congrArg (i ≫ ·) (map_add (R.hom ⟨2⟩ ⟨2⟩) a b)).trans ?_⟩
    rw [Preadditive.comp_add]
    exact (congrArg₂ (· + ·) hc hd).trans (add_smul c d _).symm
  | single p c =>
    have h₁ : (Finsupp.single p c : {p : PartitionDiagram 2 2 // IsMatching p} →₀ k) =
        c • (DiagramCategory.ofDiagram p.1 : (⟨2⟩ : BrauerCategory k δ) ⟶ ⟨2⟩) := by
      rw [brauer_ofDiagram p.2]
      exact (Finsupp.smul_single_one p c).symm
    have key : ∃ d : k, i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p.1) = d • i := by
      rcases matching_two_cases p.2 with h | h | h
      · refine ⟨1, ?_⟩
        rw [h, one_smul]
        exact (congrArg (i ≫ ·) (R.hom_id ⟨2⟩)).trans (Category.comp_id i)
      · exact ⟨-1, by rw [h, hi, neg_one_smul]⟩
      · refine ⟨0, ?_⟩
        have h₁ : i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p.1) =
            -(i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p.1)) := by
          conv_lhs => rw [← brauer_swap_comp p.2 h, ← R.hom_comp, ← Category.assoc, hi,
            Preadditive.neg_comp]
        have h₂ : (2 : k) • (i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram p.1)) = 0 := by
          rw [two_smul]
          exact add_eq_zero_iff_eq_neg.2 h₁
        rw [(smul_eq_zero.1 h₂).resolve_left h2, zero_smul]
    obtain ⟨d, hd⟩ := key
    refine ⟨c * d, (congrArg (i ≫ ·) ((congrArg _ h₁).trans
      (map_smul (R.hom ⟨2⟩ ⟨2⟩) c _))).trans ?_⟩
    rw [Linear.comp_smul, hd, smul_smul]

/-- Two involutions that agree up to a sign have the same eigenspaces, with that sign. -/
theorem comp_hom_comp_eq {D : Type*} [Category* D] [Preadditive D] [Linear k D] {X T W : D}
    (hε : ε * ε = 1) (e : T ≅ W) {σ : T ⟶ T} {b : W ⟶ W} (h : e.hom ≫ b ≫ e.inv = ε • σ) {i : X ⟶ T}
    {s : k} : (i ≫ e.hom) ≫ b = (ε * s) • (i ≫ e.hom) ↔ i ≫ σ = s • i := by
  have hb : b = ε • (e.inv ≫ σ ≫ e.hom) := by
    rw [← Linear.comp_smul, ← Linear.smul_comp, ← h]
    simp
  have h₁ : (i ≫ e.hom) ≫ b = (ε • (i ≫ σ)) ≫ e.hom := by
    rw [hb]
    simp
  rw [h₁, ← Linear.smul_comp _ _ _ (ε * s), cancel_mono, mul_smul]
  constructor
  · intro h₂
    have h₃ := congrArg (ε • ·) h₂
    simpa only [smul_smul, ← mul_assoc, hε, one_mul, one_smul] using h₃
  · exact congrArg (ε • ·)

/-- For a transcendental parameter the square of `V` has a simple direct summand `X` on which the
symmetry is `-ε`. It is no summand of `S^ν V` for `|ν| < 2`, and it is not a summand of the part of
`V ⊗ V` on which the symmetry is `ε`. -/
theorem exists_simple_square (R : DeligneCategory.OfBrauer.{w, u} k δ ε) (hδ : Transcendental ℤ δ) :
    ∃ X : R.D, Simple X ∧ (∃ (i : X ⟶ R.V ⊗ R.V) (π : R.V ⊗ R.V ⟶ X), i ≫ π = 𝟙 X ∧
        i ≫ (β_ R.V R.V).hom = (-ε) • i) ∧
      (∀ ν : YoungDiagram, ν.cells.card < 2 → ¬ R.IsSchurSummand X ν) ∧
        ∀ j : X ⟶ R.V ⊗ R.V, j ≫ (β_ R.V R.V).hom = ε • j → j = 0 := by
  have h2 : (2 : k) ≠ 0 := fun h₀ => hδ ⟨2, two_ne_zero, (map_ofNat _ 2).trans h₀⟩
  have hneg {X Y : R.D} {f : X ⟶ Y} (hf : f = -f) : f = 0 := by
    have : (2 : k) • f = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 hf
    exact (smul_eq_zero.1 this).resolve_left h2
  obtain ⟨X, i, π, hs, h, hπ⟩ := deligne_exists_simple_square R hδ
  have hi : i ≫ R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = -i := by
    generalize R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) = σ at hπ
    have h₁ : i = i ≫ ((2⁻¹ : k) • (𝟙 (tensorPow R.V 2) - σ)) := by
      rw [← hπ, ← Category.assoc, h, Category.id_comp]
    have h₂ : (2 : k) • i = i - i ≫ σ := by
      conv_lhs => rw [h₁]
      rw [Linear.comp_smul, smul_smul, mul_inv_cancel₀ h2, one_smul, Preadditive.comp_sub]
      exact congrArg (· - _) (Category.comp_id i)
    rw [two_smul, eq_sub_iff_add_eq, add_assoc, add_eq_left, add_comm] at h₂
    exact eq_neg_of_add_eq_zero_left h₂
  have hε := BraidAction.mul_self_eq_one R
  obtain ⟨e, he⟩ : ∃ e : tensorPow R.V 2 ≅ R.V ⊗ R.V, e.hom ≫ (β_ R.V R.V).hom ≫ e.inv =
      ε • R.hom ⟨2⟩ ⟨2⟩ (DiagramCategory.ofDiagram PartitionDiagram.swap) :=
    ⟨whiskerLeftIso R.V (ρ_ R.V), R.braiding_hom⟩
  refine ⟨X, hs, ⟨i ≫ e.hom, e.inv ≫ π, ?_, ?_⟩, ?_, fun j hj => ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, h]
  · rw [← mul_neg_one]
    exact (comp_hom_comp_eq hε e he).2 (hi.trans (neg_one_smul k i).symm)
  · rintro ν hν ⟨i', π', h'⟩
    have hc : Fintype.card ν.cells < 2 := by rwa [Fintype.card_coe]
    refine id_nonzero X (h'.symm.trans ?_)
    suffices hπ' : π' = 0 by rw [hπ', comp_zero, comp_zero]
    suffices hπi : π' ≫ i = 0 by rw [← Category.comp_id π', ← h, ← Category.assoc, hπi, zero_comp]
    clear h'
    generalize Fintype.card ν.cells = N at hc i' π'
    interval_cases N
    · obtain ⟨f, hf⟩ := (R.hom ⟨0⟩ ⟨2⟩).surjective (π' ≫ i)
      obtain ⟨a, rfl⟩ := exists_eq_smul_ofDiagram_top rfl f
      refine hneg ?_
      rw [← Preadditive.comp_neg, ← hi, ← Category.assoc, ← hf, LinearEquiv.map_smul,
        Linear.smul_comp, R.hom_comp, BrauerCategory.cup_comp_swap]
    · exact hom_eq_zero_of_odd R (by decide) _
  · obtain ⟨i', rfl⟩ : ∃ i' : X ⟶ tensorPow R.V 2, i' ≫ e.hom = j := ⟨j ≫ e.inv, by simp⟩
    have h₁ := (comp_hom_comp_eq (s := 1) hε e he).1 (hj.trans (by rw [mul_one]))
    obtain ⟨c, hc⟩ := exists_comp_eq_smul R h2 hi (π ≫ i')
    rw [← Category.assoc, h, Category.id_comp] at hc
    rw [one_smul] at h₁
    have h₃ : i' = 0 := by
      refine hneg ?_
      conv_lhs => rw [← h₁, hc, Linear.smul_comp, hi, smul_neg, ← hc]
    rw [h₃, zero_comp]

/-- In the symplectic categories the simple summand of `V ⊗ V` on which the crossing is `-1` lies in
the symmetric square: it has the label `(2)`, not `(1, 1)`. -/
theorem exists_isSimpleLabel_rowTwo (R : DeligneCategory.OfBrauer.{w, u} k δ (-1))
    (hδ : Transcendental ℤ δ) :
    ∃ X : R.D, R.IsSimpleLabel X rowTwo ∧ ¬ R.IsSimpleLabel X colTwo := by
  have h2 : (2 : k) ≠ 0 := fun h₀ => hδ ⟨2, two_ne_zero, (map_ofNat _ 2).trans h₀⟩
  obtain ⟨X, hs, ⟨i, π, h, hi⟩, hν, hj⟩ := exists_simple_square R hδ
  refine ⟨X, ⟨hs, (isSchurSummand_rowTwo_iff R h2 X).2 ⟨i, π, h, ?_⟩, hν⟩, fun h' => ?_⟩
  · rw [hi, neg_neg, one_smul]
  · obtain ⟨j, ϖ, hϖ, hj'⟩ := (isSchurSummand_colTwo_iff R h2 X).1 h'.2.1
    refine id_nonzero X (hϖ.symm.trans ?_)
    rw [hj j (hj'.trans (neg_one_smul k j).symm), zero_comp]

/-- In the orthogonal categories the simple summand of `V ⊗ V` on which the crossing is `-1` is the
exterior square: it has the label `(1, 1)`, not `(2)`. -/
theorem exists_isSimpleLabel_colTwo (R : DeligneCategory.OfBrauer.{w, u} k δ 1)
    (hδ : Transcendental ℤ δ) :
    ∃ X : R.D, R.IsSimpleLabel X colTwo ∧ ¬ R.IsSimpleLabel X rowTwo := by
  have h2 : (2 : k) ≠ 0 := fun h₀ => hδ ⟨2, two_ne_zero, (map_ofNat _ 2).trans h₀⟩
  obtain ⟨X, hs, ⟨i, π, h, hi⟩, hν, hj⟩ := exists_simple_square R hδ
  refine ⟨X, ⟨hs, (isSchurSummand_colTwo_iff R h2 X).2 ⟨i, π, h, ?_⟩, hν⟩, fun h' => ?_⟩
  · rw [hi, neg_one_smul]
  · obtain ⟨j, ϖ, hϖ, hj'⟩ := (isSchurSummand_rowTwo_iff R h2 X).1 h'.2.1
    refine id_nonzero X (hϖ.symm.trans ?_)
    rw [hj j (hj'.trans (one_smul k j).symm), zero_comp]

end SchurSummand

section Existence

open Limits Idempotents MatchingCategory

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon
  CategoryTheory.Idempotents.Karoubi.monoidalCategoryStruct
  CategoryTheory.Idempotents.Karoubi.monoidalCategory
  TensorCat.matCompletionLinear
  CategoryTheory.Idempotents.Karoubi.linear
  CategoryTheory.Mat_.symmetricCategory
  CategoryTheory.Mat_.embeddingFunctorMonoidal
  CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Idempotents.Karoubi.braidedCategory
  CategoryTheory.Idempotents.Karoubi.symmetricCategory
  CategoryTheory.Idempotents.Karoubi.toKaroubiBraided
  CategoryTheory.Idempotents.Karoubi.rightRigidCategory
  CategoryTheory.Mat_.embedding_linear
  CategoryTheory.Mat_.monoidalLinear_envelope
  CategoryTheory.Idempotents.Karoubi.toKaroubi_linear
  CategoryTheory.Idempotents.Karoubi.monoidalLinear

/-- Deligne's categories exist, for every value of the loop `δ` and every sign `ε`: the Karoubi
envelope of the additive envelope of the category of perfect matchings, in which the symmetry of
`[n]` and `[m]` is `ε ^ (n * m)` times the crossing. With `ε = 1` this is `Rep(O_δ)`, with `ε = -1`
and `δ = -2t` it is `Rep(Sp_{2t})`. -/
noncomputable def ofBrauerEnvelope (k : Type (max 1 w)) [Field k] (δ : k) {ε : k} (hε : ε * ε = 1) :
    DeligneCategory.OfBrauer.{max 1 w, max 1 w} k δ ε :=
  letI : SymmetricCategory (MatchingCategory k δ) := MatchingCategory.symmetricCategory hε
  letI : RightRigidCategory (MatchingCategory k δ) :=
    rightRigidCategoryOfTensorPow (V k δ) exists_iso_tensorPow
  letI : RigidCategory (Karoubi (Mat_ (MatchingCategory k δ))) :=
    BraidedCategory.rigidCategoryOfRightRigidCategory
  let F := Mat_.embedding (MatchingCategory k δ) ⋙ toKaroubi (Mat_ (MatchingCategory k δ))
  { D := Karoubi (Mat_ (MatchingCategory k δ))
    isIdempotentComplete := inferInstance
    V := F.obj (V k δ)
    selfDual := Functor.Monoidal.mapExactPairing F (V k δ) (V k δ)
    hom X Y := imageHom F X.as Y.as
    hom_id X := imageHom_identity F X.as
    hom_comp f g := imageHom_comp F f g
    whiskerLeft_hom f := whiskerLeft_imageHom F f
    whiskerRight_hom f := whiskerRight_imageHom F f
    braiding_hom := braiding_imageHom F (braiding_ofMatchings hε)
    coevaluation_hom := coevaluation_imageHom F
    evaluation_hom := evaluation_imageHom F
    retract := Idempotents.Karoubi.exists_retract_tensorPow (V k δ) exists_iso_tensorPow }

end Existence

end ComplementaryLemmas
