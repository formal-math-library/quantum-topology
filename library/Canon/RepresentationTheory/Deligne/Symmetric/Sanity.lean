import Canon.RepresentationTheory.Deligne.Symmetric
import Mathlib.CategoryTheory.Idempotents.Biproducts

namespace CategoryTheory

namespace PartitionDiagram

variable {n m l : ℕ}

/-- The composite of two single diagrams. -/
theorem linComp_single {R : Type*} [CommRing R]
    (w : PartitionDiagram n m → PartitionDiagram m l → R) (p : PartitionDiagram n m)
    (q : PartitionDiagram m l) :
    linComp w (Finsupp.single p 1) (Finsupp.single q 1) = Finsupp.single (p.comp q) (w p q) := by
  simp only [linComp]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;>
    simp only [mul_one, mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero]

/-- In the stacking of two one-block diagrams every point meets the middle. -/
theorem stack_top_top_mid (i : Fin m) (x : Fin n ⊕ Fin m ⊕ Fin l) :
    ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l)) x (Sum.inr (Sum.inl i)) := by
  rcases x with a | b | c
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inl a, Sum.inr i, rfl, rfl, trivial⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨Sum.inr b, Sum.inr i, rfl, rfl, trivial⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨Sum.inr c, Sum.inl i, rfl, rfl, trivial⟩)

/-- The stacking of two one-block diagrams through a nonempty middle is one block. -/
theorem stack_top_top (i : Fin m) (x y : Fin n ⊕ Fin m ⊕ Fin l) :
    ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l)) x y :=
  Relation.EqvGen.trans _ _ _ (stack_top_top_mid i x)
    (Relation.EqvGen.symm _ _ (stack_top_top_mid i y))

/-- Its quotient is a point. -/
theorem subsingleton_stack_top (i : Fin m) :
    Subsingleton (_root_.Quotient ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l))) :=
  ⟨fun a b => _root_.Quotient.inductionOn₂ a b fun x y =>
    _root_.Quotient.sound (stack_top_top i x y)⟩

/-- The composite of two one-block diagrams through a nonempty middle is one block. -/
theorem comp_top_top (i : Fin m) :
    (⊤ : PartitionDiagram n m).comp (⊤ : PartitionDiagram m l) = ⊤ :=
  Setoid.ext fun _ _ => iff_of_true ((Setoid.comap_rel _ _ _ _).2 (stack_top_top i _ _)) trivial

/-- `[1] → [1]` has one point per side, so the identity is the one-block diagram. -/
theorem identity_one : identity 1 = ⊤ :=
  Setoid.ext fun _ _ => iff_of_true (Setoid.ker_def.2 (Subsingleton.elim _ _)) trivial

/-- Every diagram `[0] → [0]` is the identity (the empty partition). -/
theorem eq_identity_zero (p : PartitionDiagram 0 0) : p = identity 0 :=
  Setoid.ext fun x _ => by rcases x with x | x <;> exact x.elim0

/-- A closed middle (`[0] → [m] → [0]`, `m ≠ 0`) is one loop. -/
theorem loops_top_top_closed (i : Fin m) :
    (⊤ : PartitionDiagram 0 m).loops (⊤ : PartitionDiagram m 0) = 1 := by
  have := subsingleton_stack_top (n := 0) (l := 0) i
  unfold loops
  refine Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl i)),
    fun x _ => ?_⟩⟩⟩
  rcases x with a | b | c
  · exact a.elim0
  · exact ⟨b, rfl⟩
  · exact c.elim0

/-- With an input present the single block is not closed: no loops. -/
theorem loops_top_top_open (i : Fin m) (a : Fin n) :
    (⊤ : PartitionDiagram n m).loops (⊤ : PartitionDiagram m l) = 0 := by
  have := subsingleton_stack_top (n := n) (l := l) i
  unfold loops
  refine Nat.card_eq_zero.2 (Or.inl ⟨fun c => ?_⟩)
  obtain ⟨b, hb⟩ := c.2 (Sum.inl a) (Subsingleton.elim _ _)
  cases hb

/-- The one-block partition of a nonempty set has one block. -/
theorem card_quotient_top {α : Type*} [Nonempty α] :
    Nat.card (_root_.Quotient (⊤ : Setoid α)) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => _root_.Quotient.inductionOn₂ a b fun _ _ => _root_.Quotient.sound trivial⟩,
      ⟨_root_.Quotient.mk _ (Classical.arbitrary α)⟩⟩

/-- Gluing two trees along `m ≠ 0` points creates `m - 1` cycles. -/
theorem cycleRank_top_top [Nonempty (Fin n ⊕ Fin m)] [Nonempty (Fin m ⊕ Fin l)] (i : Fin m) :
    (⊤ : PartitionDiagram n m).cycleRank (⊤ : PartitionDiagram m l) = m - 1 := by
  have := subsingleton_stack_top (n := n) (l := l) i
  have : Nonempty (_root_.Quotient ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l))) :=
    ⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl i))⟩
  have h1 : Nat.card (_root_.Quotient
      ((⊤ : PartitionDiagram n m).stack (⊤ : PartitionDiagram m l))) = 1 := Nat.card_unique
  unfold cycleRank
  rw [h1, card_quotient_top, card_quotient_top]
  push_cast
  ring

/-- Stacking `⊥ : [1] → [1]` on itself joins nothing. -/
theorem stack_bot_bot : (⊥ : PartitionDiagram 1 1).stack (⊥ : PartitionDiagram 1 1) = ⊥ := by
  refine Setoid.ext fun a b => ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel x y hr =>
      rcases hr with ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩
      · exact congrArg _ (h : a = b)
      · exact congrArg _ (h : a = b)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · exact (h : a = b) ▸ Relation.EqvGen.refl a

/-- The composite `⊥ ≫ ⊥` on `[1]` is `⊥`. -/
theorem comp_bot_bot : (⊥ : PartitionDiagram 1 1).comp (⊥ : PartitionDiagram 1 1) = ⊥ := by
  refine Setoid.ext fun a b => ?_
  change (PartitionDiagram.stack ⊥ ⊥) _ _ ↔ _
  rw [stack_bot_bot]
  change Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) a = Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) b ↔ a = b
  revert a b
  decide

/-- The middle point of `⊥ ≫ ⊥` on `[1]` is one closed component. -/
theorem loops_bot_bot : (⊥ : PartitionDiagram 1 1).loops (⊥ : PartitionDiagram 1 1) = 1 := by
  unfold loops
  rw [stack_bot_bot, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨c, hc⟩ ⟨d, hd⟩ => ?_⟩,
    ⟨⟨_root_.Quotient.mk _ (Sum.inr (Sum.inl 0)), fun x hx => ⟨0, _root_.Quotient.exact hx⟩⟩⟩⟩
  induction c using _root_.Quotient.inductionOn with | h x => ?_
  induction d using _root_.Quotient.inductionOn with | h y => ?_
  obtain ⟨b, rfl⟩ := hc x rfl
  obtain ⟨b', rfl⟩ := hd y rfl
  obtain rfl : b = b' := Subsingleton.elim b b'
  rfl

/-- Juxtaposing two through strands gives the identity of `[2]` (blocks kept apart, shifted).
Catalogue: qt-def-partition-category. -/
theorem tensor_identity_one : (identity 1).tensor (identity 1) = identity 2 := by
  have h0 : (finSumFinEquiv.symm (0 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv.symm (1 : Fin (1 + 1)) : Fin 1 ⊕ Fin 1) = Sum.inr 0 := rfl
  refine Setoid.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one, Setoid.refl, Setoid.ker_def,
      identity, Sum.map_inl, Sum.map_inr, h0, h1, Equiv.sumSumSumComm_apply, Equiv.sumComm_apply,
      Function.comp_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
      Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumAssoc_apply_inl_inl,
      Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, Sum.swap_inl, Sum.swap_inr,
      Sum.inl.injEq, Sum.inr.injEq, Quotient.eq, Sum.elim_inl, Sum.elim_inr, id_eq, reduceCtorEq,
      zero_ne_one, one_ne_zero]

/-- The identity diagram `[2] → [2]` is planar (its two strands are nested, not crossed).
Catalogue: qt-def-planar-partition-category. -/
theorem identity_two_isNoncrossing : (identity 2).IsNoncrossing := by
  unfold IsNoncrossing
  simp only [Setoid.ker_def]
  decide

/-- The crossing `[2] → [2]` is not planar.
Catalogue: qt-def-planar-partition-category. -/
theorem swap_not_isNoncrossing : ¬ swap.IsNoncrossing := fun h => by
  have := h (Sum.inl 0) (Sum.inl 1) (Sum.inr 1) (Sum.inr 0) (by decide) (by decide) (by decide)
    (Setoid.ker_def.2 (by decide)) (Setoid.ker_def.2 (by decide))
  exact absurd (Setoid.ker_def.1 this) (by decide)

/-- The discrete partition (all singletons) refines every partition.
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
theorem bot_isRefinementOf (P : PartitionDiagram m n) :
    (⊥ : PartitionDiagram m n).IsRefinementOf P :=
  bot_le

/-- `e_⊥ : V → V` (no imposed equalities) is the all-ones matrix.
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
theorem toMatrix_bot (k : Type*) [Semiring k] (X : Type*) :
    toMatrix k X (⊥ : PartitionDiagram 1 1) = Matrix.of fun _ _ => 1 := by
  ext y x
  simp only [toMatrix, Setoid.ker_def, forall_eq', implies_true, ↓reduceIte, Matrix.of_apply]

/-- Lemma 9.12.1 in its easiest instance: `e_⊥ ∘ e_⊥ = |X| e_⊥` on `V = k^X` (one free middle).
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
theorem toMatrix_bot_mul_self (k : Type*) [CommSemiring k] (X : Type*) [Fintype X] [DecidableEq X] :
    toMatrix k X (⊥ : PartitionDiagram 1 1) * toMatrix k X ⊥ =
      (Fintype.card X : k) • toMatrix k X ⊥ := by
  rw [toMatrix_bot]
  ext y x
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_const,
    Finset.card_singleton, pow_one, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]

open Classical in
/-- `e_{id} : V → V` (the block `{0, 0'}` forces `y 0 = x 0`) is the identity matrix.
Catalogue: qt-def-set-partition-basis-of-hom-v-m-v-k-the-ep-elements. -/
theorem toMatrix_identity_one (k : Type*) [Zero k] [One k] (X : Type*) :
    toMatrix k X (identity 1) = 1 := by
  ext y x
  have hxy : (∀ a b, identity 1 a b → Sum.elim x y a = Sum.elim x y b) ↔ y = x :=
    ⟨fun h => funext fun i => by
      rw [Subsingleton.elim i 0]
      exact h (Sum.inr 0) (Sum.inl 0) (Setoid.ker_def.2 rfl),
     fun h a b hab => by
      subst h
      rcases a with a | a <;> rcases b with b | b <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subsingleton.elim a b]⟩
  simp only [toMatrix, Matrix.of_apply, Matrix.one_apply, hxy]

/-- The braiding `[1] ⊗ [1] → [1] ⊗ [1]` is the crossing diagram.
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
theorem braid_one_one : braid 1 1 = swap :=
  Setoid.ext fun a b => by
    simp only [Setoid.ker_def]
    revert a b
    decide

end PartitionDiagram

open PartitionDiagram

section Deligne

variable {k : Type*} [CommRing k] {t : k}

/-- In `Rep(S_t)`, unit then counit is `t` (a closed component, `ε ∘ η = n` on `k^n`).
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
theorem DeligneCategory.Pre.unit_comp_counit :
    (show (⟨0⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩ from Finsupp.single (⊤ : PartitionDiagram 0 1) 1) ≫
      (show (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨0⟩ from
        Finsupp.single (⊤ : PartitionDiagram 1 0) 1) =
      t • 𝟙 _ := by
  rw [WeightedPartitionCategory.comp_def, linComp_single, loops_top_top_closed (0 : Fin 1),
    eq_identity_zero (PartitionDiagram.comp _ _)]
  simp only [pow_one]
  exact (Finsupp.smul_single_one _ _).symm

/-- `dim [1] = t`: cup then cap is `t` (the formula `dim [m] = t^m` at `m = 1`).
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
theorem DeligneCategory.Pre.cup_comp_cap :
    (show (⟨0⟩ : DeligneCategory.Pre k t) ⟶ ⟨2⟩ from Finsupp.single (⊤ : PartitionDiagram 0 2) 1) ≫
      (show (⟨2⟩ : DeligneCategory.Pre k t) ⟶ ⟨0⟩ from
        Finsupp.single (⊤ : PartitionDiagram 2 0) 1) =
      t • 𝟙 _ := by
  rw [WeightedPartitionCategory.comp_def, linComp_single, loops_top_top_closed (0 : Fin 2),
    eq_identity_zero (PartitionDiagram.comp _ _)]
  simp only [pow_one]
  exact (Finsupp.smul_single_one _ _).symm

/-- `V` is special: comultiplication then multiplication is the identity (`μ ∘ Δ = id` on `k^n`).
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
theorem DeligneCategory.Pre.comul_comp_mul :
    (show (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨2⟩ from Finsupp.single (⊤ : PartitionDiagram 1 2) 1) ≫
      (show (⟨2⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩ from
        Finsupp.single (⊤ : PartitionDiagram 2 1) 1) =
      𝟙 _ := by
  rw [WeightedPartitionCategory.comp_def, linComp_single,
    loops_top_top_open (0 : Fin 2) (0 : Fin 1),
    comp_top_top (n := 1) (l := 1) (0 : Fin 2), WeightedPartitionCategory.id_def, identity_one]
  simp only [pow_zero]

/-- The comparison with `e_P` on the smallest instance: in `Rep(S_t)` on `[1] → [1]`,
`e_⊥ ≫ e_⊥ = t e_⊥` (one closed middle point), which at `t = |X|` is `toMatrix_bot_mul_self`
under `e_P ↦ toMatrix k X P`.
Catalogue: qt-def-deligne-category-of-the-symmetric-group. -/
theorem DeligneCategory.Pre.bot_comp_bot :
    (show (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩ from Finsupp.single (⊥ : PartitionDiagram 1 1) 1) ≫
      (show (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩ from Finsupp.single ⊥ 1) =
      t • (show (⟨1⟩ : DeligneCategory.Pre k t) ⟶ ⟨1⟩ from Finsupp.single ⊥ 1) := by
  rw [WeightedPartitionCategory.comp_def, PartitionDiagram.linComp,
    Finsupp.sum_single_index, Finsupp.sum_single_index, comp_bot_bot, loops_bot_bot, pow_one,
    mul_one, mul_one]
  · exact (Finsupp.smul_single_one _ _).symm
  all_goals simp only [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero]

/-- `P_{1,t}` has unit `1` with `1 * 1 = 1`.
Catalogue: qt-def-partition-algebra. -/
theorem PartitionAlgebra.one_mul_one : (1 : PartitionAlgebra k t 1) * 1 = 1 := by
  change linComp (fun p q => t ^ p.loops q) (Finsupp.single (identity 1) 1)
    (Finsupp.single (identity 1) 1) = Finsupp.single (identity 1) 1
  rw [linComp_single, identity_one, loops_top_top_open (0 : Fin 1) (0 : Fin 1),
    comp_top_top (n := 1) (l := 1) (0 : Fin 1)]
  simp only [pow_zero]

/-- In `P_{2,t}` the one-block diagram (`Δ ∘ μ`) is idempotent, with no factor of `t`.
Catalogue: qt-def-partition-algebra. -/
theorem PartitionAlgebra.top_mul_top :
    (show PartitionAlgebra k t 2 from Finsupp.single (⊤ : PartitionDiagram 2 2) 1) *
      (show PartitionAlgebra k t 2 from Finsupp.single (⊤ : PartitionDiagram 2 2) 1) =
      (show PartitionAlgebra k t 2 from Finsupp.single (⊤ : PartitionDiagram 2 2) 1) := by
  change linComp (fun p q => t ^ p.loops q) (Finsupp.single (⊤ : PartitionDiagram 2 2) 1)
    (Finsupp.single (⊤ : PartitionDiagram 2 2) 1) = Finsupp.single (⊤ : PartitionDiagram 2 2) 1
  rw [linComp_single, loops_top_top_open (0 : Fin 2) (0 : Fin 2),
    comp_top_top (n := 2) (l := 2) (0 : Fin 2)]
  simp only [pow_zero]

end Deligne

section SikoraWestbury

variable {R : Type*} [CommRing R] {δ : Rˣ}

/-- Unit then counit (a closed tree) is `1` in the SW partition category.
Catalogue: qt-def-partition-category. -/
theorem PartitionCategory.unit_comp_counit :
    (show (⟨0⟩ : PartitionCategory R δ) ⟶ ⟨1⟩ from Finsupp.single (⊤ : PartitionDiagram 0 1) 1) ≫
      (show (⟨1⟩ : PartitionCategory R δ) ⟶ ⟨0⟩ from Finsupp.single (⊤ : PartitionDiagram 1 0) 1) =
      𝟙 _ := by
  rw [WeightedPartitionCategory.comp_def, linComp_single,
    cycleRank_top_top (n := 0) (l := 0) (0 : Fin 1), eq_identity_zero (PartitionDiagram.comp _ _)]
  simp only [Nat.cast_one, sub_self, zpow_ofNat, pow_zero, Units.val_one,
    WeightedPartitionCategory.id_def]

/-- Comultiplication then multiplication (one cycle) is `δ` times the identity.
Catalogue: qt-def-partition-category. -/
theorem PartitionCategory.comul_comp_mul :
    (show (⟨1⟩ : PartitionCategory R δ) ⟶ ⟨2⟩ from Finsupp.single (⊤ : PartitionDiagram 1 2) 1) ≫
      (show (⟨2⟩ : PartitionCategory R δ) ⟶ ⟨1⟩ from Finsupp.single (⊤ : PartitionDiagram 2 1) 1) =
      (δ : R) • 𝟙 _ := by
  rw [WeightedPartitionCategory.comp_def, linComp_single,
    cycleRank_top_top (n := 1) (l := 1) (0 : Fin 2), comp_top_top (n := 1) (l := 1) (0 : Fin 2),
    WeightedPartitionCategory.id_def, identity_one]
  rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, zpow_one]
  exact (Finsupp.smul_single_one _ _).symm

/-- Juxtaposition of morphisms: `𝟙 [1] ⊗ 𝟙 [1] = 𝟙 [2]`.
Catalogue: qt-def-partition-category. -/
theorem PartitionCategory.tensorHom_id_one :
    WeightedPartitionCategory.tensorHom (𝟙 (⟨1⟩ : PartitionCategory R δ)) (𝟙 ⟨1⟩) =
      𝟙 (⟨2⟩ : PartitionCategory R δ) := by
  rw [WeightedPartitionCategory.tensorHom, WeightedPartitionCategory.id_def,
    WeightedPartitionCategory.id_def, Finsupp.sum_single_index, Finsupp.sum_single_index,
    tensor_identity_one, mul_one]
  all_goals simp only [mul_zero, zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero]

/-- The identity `[2] → [2]` lies in `Mor^p([2], [2])`.
Catalogue: qt-def-planar-partition-category. -/
theorem PartitionCategory.identity_mem_planarHom :
    Finsupp.single (identity 2) (1 : R) ∈ PartitionCategory.planarHom R 2 2 :=
  Finsupp.single_mem_supported R _ identity_two_isNoncrossing

end SikoraWestbury

section RepSn

/-- `S_X` acts on `V = k[X]` by permuting the basis: the swap moves `e₀` to `e₁`.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
theorem permRep_swap :
    (permRep ℚ (Fin 2)).ρ (Equiv.swap 0 1)
        (MonoidAlgebra.single (0 : Fin 2) (1 : ℚ)) = MonoidAlgebra.single (1 : Fin 2) (1 : ℚ) := by
  simp only [Fin.isValue, Representation.ofMulAction_single, Equiv.Perm.smul_def,
    Equiv.swap_apply_left]

/-- `C_n` depends on `m`: on the object `0` (`𝟙_`, the trivial representation) the swap acts as
the identity, on the object `1` (`V ⊗ 𝟙_`) it does not.
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
theorem permTensorCategory_swap :
    ((inducedFunctor (tensorPow (permRep ℚ (Fin 2)))).obj
        ((0 : ℕ) : PermTensorCategory ℚ (Fin 2))).ρ (Equiv.swap 0 1) = 1 ∧
      ((inducedFunctor (tensorPow (permRep ℚ (Fin 2)))).obj
        ((1 : ℕ) : PermTensorCategory ℚ (Fin 2))).ρ (Equiv.swap 0 1) ≠ 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : (MonoidalCategoryStruct.tensorObj (permRep ℚ (Fin 2))
      (MonoidalCategoryStruct.tensorUnit (Rep ℚ (Equiv.Perm (Fin 2))))).ρ (Equiv.swap 0 1) = 1 := h
  have key := Rep.hom_comm_apply (MonoidalCategory.rightUnitor (permRep ℚ (Fin 2))).hom
    (Equiv.swap 0 1) ((MonoidalCategory.rightUnitor (permRep ℚ (Fin 2))).inv.hom
      (MonoidAlgebra.single (0 : Fin 2) (1 : ℚ)))
  rw [h', Module.End.one_apply] at key
  simp only [Rep.tensor_V, Rep.tensorUnit_V, Rep.tensor_ρ, Rep.tensorUnit_ρ,
    Rep.hom_hom_rightUnitor, Rep.hom_inv_rightUnitor, Fin.isValue,
    Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.rid_symm_apply,
    Representation.TensorProduct.rid_apply, one_smul, Representation.ofMulAction_single,
    Equiv.Perm.smul_def, Equiv.swap_apply_left] at key
  exact absurd ((MonoidAlgebra.single_left_inj one_ne_zero).1 key) (by decide)

/-- `Rep(S_n)` is idempotent complete (the Karoubian envelope was taken).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
theorem repSymmetricGroup_isIdempotentComplete (k X : Type) [Field k] :
    IsIdempotentComplete (RepSymmetricGroup k X) := inferInstance

/-- `Rep(S_n)` has finite biproducts (the additive completion was taken).
Catalogue: qt-con-karoubian-envelope-reformulation-of-rep-sn. -/
theorem repSymmetricGroup_hasFiniteBiproducts (k X : Type) [Field k] :
    Limits.HasFiniteBiproducts (RepSymmetricGroup k X) :=
  Idempotents.Karoubi.karoubi_hasFiniteBiproducts

end RepSn

section Inhabitant

/-- The generating object `V = [1]` of SW's symmetric partition category over the generic ring
`ℤ[δ^{±1}]` with `δ = T` (a composite carrying `δ ^ b₁`): the weight is a concrete unit. The
type is `PartitionCategory (LaurentPolynomial ℤ) T` unfolded to its `WeightedPartitionCategory`.
See more: SW, Confluence theory for graphs, §8.1, unnumbered.
Catalogue: qt-def-partition-category. -/
noncomputable def PartitionCategory.genericV :
    WeightedPartitionCategory (LaurentPolynomial ℤ) fun _ _ _ p q =>
      (((LaurentPolynomial.isUnit_T 1).unit ^ p.cycleRank q : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) :=
  ⟨1⟩

/-- The unfolded type is SW's partition category `PartitionCategory (LaurentPolynomial ℤ) T`.
Catalogue: qt-def-partition-category. -/
noncomputable example :
    PartitionCategory (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T 1).unit :=
  PartitionCategory.genericV

end Inhabitant

end CategoryTheory
