import Canon.Skein.Graph.TensorEvaluation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Trace

universe u v

open TensorProduct

open scoped MatrixGroups

noncomputable section

namespace Skein

open SikoraGraph

variable {G : Type u} [Group G] {n : ℕ} {R : Type v} [CommRing R]

/-- The bare loop labelled `c`. -/
def circleLabelledRep (n : ℕ) (c : ConjClasses G) : LabelledGraphRep G n :=
  ⟨circle, fun v ↦ v.elim, ⟨fun e ↦ Empty.elim e, fun _ ↦ c⟩⟩

/-- The bare loop labelled `c`, built on the loop set `Fin 1` instead of `Unit`. -/
def circleLabelledRep' (n : ℕ) (c : ConjClasses G) : LabelledGraphRep G n :=
  ⟨ofSubsingleton Empty Empty (Fin 1) Empty.elim Empty.elim fun v ↦ v.elim, fun v ↦ v.elim,
    ⟨fun e ↦ Empty.elim e, fun _ ↦ c⟩⟩

/-- Two bare loops, `false` labelled `c` and `true` labelled `c'`. -/
def twoLoopsRep (n : ℕ) (c c' : ConjClasses G) : LabelledGraphRep G n :=
  ⟨ofSubsingleton Empty Empty Bool Empty.elim Empty.elim fun v ↦ v.elim, fun v ↦ v.elim,
    ⟨fun e ↦ Empty.elim e, fun b ↦ bif b then c' else c⟩⟩

/-- The empty labelled graph. -/
def emptyLabelledRep (n : ℕ) : LabelledGraphRep G n :=
  ⟨empty, fun v ↦ v.elim, ⟨fun e ↦ Empty.elim e, fun l ↦ Empty.elim l⟩⟩

/-- The loop labels occurring in a class of `𝒢_n(G)`. -/
def loopLabels : LabelledGn G n → Set (ConjClasses G) :=
  Quot.lift (fun D ↦ Set.range D.label.loop) fun D D' ⟨φ, _, hL⟩ ↦ by
    ext c
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨φ.L l, hL l⟩
    · rintro ⟨l', rfl⟩
      exact ⟨φ.L.symm l', by rw [← hL, Equiv.apply_symm_apply]⟩

/-- The edge labels occurring in a class of `𝒢_n'(G)`. -/
def edgeLabels : LabelledGnPrime G n → Set G :=
  Quot.lift (fun D ↦ Set.range D.label.edge) fun D D' ⟨φ, _, _, hE, _⟩ ↦ by
    ext g
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨φ.E e, hE e⟩
    · rintro ⟨e', rfl⟩
      exact ⟨φ.E.symm e', by rw [← hE, Equiv.apply_symm_apply]⟩

/-- Loops with different labels give different elements of `𝒢_n(G)`. -/
theorem labelledGn_circle_injective (c c' : ConjClasses G)
    (h : (Quot.mk _ (circleLabelledRep n c) : LabelledGn G n) = Quot.mk _ (circleLabelledRep n c')) : c = c' := by
  have hc : c ∈ loopLabels (Quot.mk _ (circleLabelledRep n c) : LabelledGn G n) := ⟨(), rfl⟩
  obtain ⟨_, hl⟩ : c ∈ loopLabels (Quot.mk _ (circleLabelledRep n c') : LabelledGn G n) := h ▸ hc
  exact hl.symm

/-- `𝒢_n(G)` consists of isomorphism classes: the loop on `Unit` and on `Fin 1` coincide. -/
theorem labelledGn_circle_eq_circle' (c : ConjClasses G) :
    (Quot.mk _ (circleLabelledRep n c) : LabelledGn G n) = Quot.mk _ (circleLabelledRep' n c) :=
  Quot.sound ⟨⟨Equiv.refl Empty, Equiv.refl Empty,
    (⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩ : Unit ≃ Fin 1),
    fun e ↦ Empty.elim e, fun e ↦ Empty.elim e, fun h ↦ Empty.elim h.1⟩,
    fun e ↦ Empty.elim e, fun _ ↦ rfl⟩

/-- Edges with different labels give different elements of `𝒢_n'(G)`. -/
theorem labelledGnPrime_interval_injective (g h : G)
    (H : (Quot.mk _ (LabelledRelGraphRep.interval n g) : LabelledGnPrime G n) =
      Quot.mk _ (LabelledRelGraphRep.interval n h)) : g = h := by
  have hg : g ∈ edgeLabels (Quot.mk _ (LabelledRelGraphRep.interval n g) : LabelledGnPrime G n) :=
    ⟨(), rfl⟩
  obtain ⟨_, he⟩ : g ∈ edgeLabels
      (Quot.mk _ (LabelledRelGraphRep.interval n h) : LabelledGnPrime G n) := H ▸ hg
  exact he.symm

variable (R) in
/-- The empty graph is the unit of `R𝒢_n(G)`. -/
theorem labelledGraphAlgebra_empty_eq_one :
    LabelledGraphAlgebra.of G n R (Quot.mk _ (emptyLabelledRep n)) = 1 :=
  (RingQuot.mkAlgHom_rel (s := labelledUnionRel G n R) R
    (Or.inr ⟨emptyLabelledRep n, ⟨fun v ↦ v.elim⟩, ⟨fun e ↦ Empty.elim e⟩,
    ⟨fun l ↦ Empty.elim l⟩, rfl, rfl⟩)).trans (map_one _)

/-- The empty type as a sum of empty types. -/
def emptyEquivSum : Empty ≃ Empty ⊕ Empty := Equiv.equivOfIsEmpty _ _

/-- The bijection `Bool ≃ Unit ⊕ Unit` of loops of `twoLoopsRep`. -/
def boolEquivUnitSum : Bool ≃ Unit ⊕ Unit :=
  ⟨fun b ↦ bif b then .inr () else .inl (), Sum.elim (fun _ ↦ false) fun _ ↦ true,
    fun b ↦ by cases b <;> rfl, fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl⟩

variable (R) in
/-- The product in `R𝒢_n(G)` of two loops is the graph with both loops. -/
theorem labelledGraphAlgebra_of_twoLoops (c c' : ConjClasses G) :
    LabelledGraphAlgebra.of G n R (Quot.mk _ (twoLoopsRep n c c')) =
      LabelledGraphAlgebra.of G n R (Quot.mk _ (circleLabelledRep n c)) *
        LabelledGraphAlgebra.of G n R (Quot.mk _ (circleLabelledRep n c')) :=
  (RingQuot.mkAlgHom_rel (s := labelledUnionRel G n R) R
    (Or.inl ⟨circleLabelledRep n c, circleLabelledRep n c', twoLoopsRep n c c',
    ⟨emptyEquivSum, emptyEquivSum, boolEquivUnitSum, fun e ↦ Empty.elim e,
      fun e ↦ Empty.elim e, fun h ↦ Empty.elim h.1, fun e ↦ Empty.elim e,
      fun b ↦ by cases b <;> rfl⟩, rfl, rfl⟩)).trans (map_mul _ _ _)

/-- The number of loops of a class of `𝒢_n(G)`. -/
def loopCount : LabelledGn G n → ℕ :=
  Quot.lift (fun D ↦ Nat.card D.graph.L) fun _ _ ⟨φ, _⟩ ↦ Nat.card_congr φ.L

variable (G n R) in
/-- The loop degree `R𝒢_n(G) → R[X]`, `[D] ↦ X ^ (number of loops of D)`: the union relation holds
in `R[X]` because the loops of `D₁ ⊔ D₂` are those of `D₁` and of `D₂`. -/
def loopDegree : LabelledGraphAlgebra G n R →ₐ[R] Polynomial R :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval fun c ↦ Polynomial.X ^ loopCount c, fun p q h ↦ by
    rcases h with ⟨D₁, D₂, D, ⟨-, -, eL, -⟩, rfl, rfl⟩ | ⟨D, -, -, hL, rfl, rfl⟩
    · rw [map_mul]
      erw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      rw [← pow_add]
      exact congrArg (Polynomial.X ^ ·) ((Nat.card_congr eL).trans Nat.card_sum)
    · rw [map_one]
      erw [MvPolynomial.aeval_X]
      exact (congrArg (Polynomial.X ^ ·) (Nat.card_of_isEmpty (α := D.graph.L))).trans
        (pow_zero _)⟩

/-- The loop degree of `[D]`. -/
theorem loopDegree_of (c : LabelledGn G n) :
    loopDegree G n R (LabelledGraphAlgebra.of G n R c) = Polynomial.X ^ loopCount c := by
  rw [loopDegree, LabelledGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact MvPolynomial.aeval_X _ _

variable (R) in
/-- Non-collapse: over a nontrivial ring the loop labelled `c` is not the unit of `R𝒢_n(G)` (its
loop degree is `X`, that of `1` is `1`). -/
theorem labelledGraphAlgebra_circle_ne_one [Nontrivial R] (c : ConjClasses G) :
    LabelledGraphAlgebra.of G n R (Quot.mk _ (circleLabelledRep n c)) ≠ 1 := fun h ↦ by
  have h1 : loopCount (Quot.mk _ (circleLabelledRep (G := G) n c) : LabelledGn G n) = 1 :=
    Nat.card_unique (α := Unit)
  have := (loopDegree_of (R := R) (Quot.mk _ (circleLabelledRep n c) : LabelledGn G n)).symm.trans
    ((congrArg (loopDegree G n R) h).trans (map_one _))
  rw [h1, pow_one] at this
  exact Polynomial.X_ne_C (1 : R) (this.trans Polynomial.C_1.symm)

/-- Over a nontrivial ring, `R𝒢_n(G)` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (LabelledGraphAlgebra G n R) :=
  ⟨⟨_, _, labelledGraphAlgebra_circle_ne_one (G := G) (n := n) R (ConjClasses.mk 1)⟩⟩

variable (R) in
/-- The label monomial `∏_l X_{inl (label l)} · ∏_e X_{inr (label e)}` of a labelled graph. -/
def LabelledGraphRep.labelMonomial (D : LabelledGraphRep G n) :
    MvPolynomial (ConjClasses G ⊕ G) R :=
  (∏ᶠ l, MvPolynomial.X (.inl (D.label.loop l))) * ∏ᶠ e, MvPolynomial.X (.inr (D.label.edge e))

/-- Isomorphic labelled graphs have the same label monomial. -/
theorem LabelledGraphRep.labelMonomial_congr {D D' : LabelledGraphRep G n}
    (h : D.Isomorphic D') : D.labelMonomial R = D'.labelMonomial R := by
  obtain ⟨φ, hE, hL⟩ := h
  unfold labelMonomial
  rw [← finprod_comp_equiv φ.L, ← finprod_comp_equiv φ.E]
  simp only [hE, hL]

variable (R) in
/-- The label monomial of a class of `𝒢_n(G)`. -/
def LabelledGn.labelMonomial : LabelledGn G n → MvPolynomial (ConjClasses G ⊕ G) R :=
  Quot.lift (LabelledGraphRep.labelMonomial R) fun _ _ h ↦ LabelledGraphRep.labelMonomial_congr h

/-- The label monomial is multiplicative under disjoint union. -/
theorem LabelledGraphRep.labelMonomial_isUnion {D₁ D₂ D : LabelledGraphRep G n}
    (h : D₁.IsUnion D₂ D) : D.labelMonomial R = D₁.labelMonomial R * D₂.labelMonomial R := by
  obtain ⟨-, eE, eL, -, -, -, hE, hL⟩ := h
  have := Fintype.ofFinite D₁.graph.L
  have := Fintype.ofFinite D₂.graph.L
  have := Fintype.ofFinite D₁.graph.E
  have := Fintype.ofFinite D₂.graph.E
  unfold labelMonomial
  rw [← finprod_comp_equiv eL.symm (f := fun l ↦
      (MvPolynomial.X (Sum.inl (D.label.loop l)) : MvPolynomial (ConjClasses G ⊕ G) R)),
    ← finprod_comp_equiv eE.symm (f := fun e ↦
      (MvPolynomial.X (Sum.inr (D.label.edge e)) : MvPolynomial (ConjClasses G ⊕ G) R))]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type, hL, hE, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]
  ring

/-- A graph with no edges and no loops has label monomial `1`. -/
theorem LabelledGraphRep.labelMonomial_of_isEmpty (D : LabelledGraphRep G n)
    [IsEmpty D.graph.E] [IsEmpty D.graph.L] : D.labelMonomial R = 1 := by
  unfold labelMonomial
  rw [finprod_of_isEmpty, finprod_of_isEmpty, one_mul]

variable (G n R) in
/-- The label monomial `R𝒢_n(G) → R[X_a : a ∈ ConjClasses G ⊕ G]`,
`[D] ↦ ∏_l X_{inl (label l)} · ∏_e X_{inr (label e)}`. -/
def labelMonomialHom : LabelledGraphAlgebra G n R →ₐ[R] MvPolynomial (ConjClasses G ⊕ G) R :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval (LabelledGn.labelMonomial R), fun p q h ↦ by
    have hX : ∀ D : LabelledGraphRep G n, MvPolynomial.aeval (R := R) (LabelledGn.labelMonomial R)
        (MvPolynomial.X (Quot.mk _ D)) = D.labelMonomial R := fun _ ↦ MvPolynomial.aeval_X _ _
    rcases h with ⟨D₁, D₂, D, hD, rfl, rfl⟩ | ⟨D, -, hE, hL, rfl, rfl⟩
    · rw [map_mul, hX, hX, hX]
      exact LabelledGraphRep.labelMonomial_isUnion hD
    · rw [map_one, hX]
      exact D.labelMonomial_of_isEmpty⟩

/-- The label monomial of `[D]`. -/
theorem labelMonomialHom_of (c : LabelledGn G n) :
    labelMonomialHom G n R (LabelledGraphAlgebra.of G n R c) = c.labelMonomial R := by
  rw [labelMonomialHom, LabelledGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact MvPolynomial.aeval_X _ _

variable (R) in
/-- The loop labelled `c` has label monomial `X_{inl c}`. -/
theorem LabelledGraphRep.labelMonomial_circle (c : ConjClasses G) :
    (circleLabelledRep n c).labelMonomial R = MvPolynomial.X (.inl c) := by
  have : Unique (circleLabelledRep (G := G) n c).graph.L := inferInstanceAs (Unique Unit)
  have : IsEmpty (circleLabelledRep (G := G) n c).graph.E := inferInstanceAs (IsEmpty Empty)
  unfold labelMonomial
  rw [finprod_unique, finprod_of_isEmpty, mul_one]
  rfl

variable (R) in
/-- Over a nontrivial ring, loops with different labels give different elements of `R𝒢_n(G)`. -/
theorem labelledGraphAlgebra_circle_injective [Nontrivial R] (c c' : ConjClasses G)
    (h : LabelledGraphAlgebra.of G n R (Quot.mk _ (circleLabelledRep n c)) =
      LabelledGraphAlgebra.of G n R (Quot.mk _ (circleLabelledRep n c'))) : c = c' := by
  have := (labelMonomialHom_of (R := R) (Quot.mk _ (circleLabelledRep n c))).symm.trans
    ((congrArg (labelMonomialHom G n R) h).trans (labelMonomialHom_of _))
  change (circleLabelledRep n c).labelMonomial R = (circleLabelledRep n c').labelMonomial R at this
  rw [LabelledGraphRep.labelMonomial_circle, LabelledGraphRep.labelMonomial_circle,
    MvPolynomial.X_inj] at this
  exact Sum.inl_injective this

/-- The vertices of a concatenation of two bare edges. -/
def concatVertexEquiv : Bool ≃ {u : Bool ⊕ Bool // u ≠ .inl false ∧ u ≠ .inr true} :=
  ⟨fun b ↦ bif b then ⟨.inl true, by decide⟩ else ⟨.inr false, by decide⟩,
    fun u ↦ Sum.elim (fun _ ↦ true) (fun _ ↦ false) u.1, fun b ↦ by cases b <;> rfl,
    fun ⟨u, hu⟩ ↦ by
      rcases u with (_ | _) | (_ | _)
      exacts [absurd rfl hu.1, rfl, rfl, absurd rfl hu.2]⟩

/-- The edges of a concatenation of two bare edges: only the merged edge. -/
def concatEdgeEquiv : Unit ≃ Option {a : Unit ⊕ Unit // a ≠ .inl () ∧ a ≠ .inr ()} :=
  ⟨fun _ ↦ none, fun _ ↦ (), fun _ ↦ rfl, fun o ↦ by
    rcases o with _ | ⟨⟨⟩ | ⟨⟩, h⟩
    exacts [rfl, absurd rfl h.1, absurd rfl h.2]⟩

/-- The edge labelled `g h` is the concatenation of the edges labelled `g` and `h`. -/
theorem isConcat_interval (g h : G) :
    (LabelledRelGraphRep.interval n g).IsConcat (LabelledRelGraphRep.interval n h)
      (LabelledRelGraphRep.interval n (g * h)) :=
  ⟨(), (), concatVertexEquiv, concatEdgeEquiv, emptyEquivSum, rfl, rfl, rfl, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, fun ⟨_, b⟩ ↦ by cases b <;> rfl, fun _ ↦ rfl,
    fun l ↦ Empty.elim l⟩

variable (R) in
/-- In `R𝒢_n'(G)`, `[E_g][E_h] = [E_{gh}]`: labels multiply in the order of the factors. -/
theorem labelledRelGraphAlgebra_interval_mul (g h : G) :
    LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n (g * h))) =
      LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n g)) *
        LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n h)) :=
  (RingQuot.mkAlgHom_rel (s := labelledConcatRel G n R) R
    (Or.inl ⟨_, _, _, isConcat_interval g h, rfl, rfl⟩)).trans
    (map_mul _ _ _)

variable (R) in
/-- The edge labelled `e` is the unit of `R𝒢_n'(G)`. -/
theorem labelledRelGraphAlgebra_interval_one :
    LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n (1 : G))) = 1 :=
  (RingQuot.mkAlgHom_rel (s := labelledConcatRel G n R) R (Or.inr ⟨rfl, rfl⟩)).trans (map_one _)

variable (n) in
/-- The edge labelled `g` together with a loop labelled `c`, on `SikoraGraph.intervalCircle`. -/
def edgeCircleRep (g : G) (c : ConjClasses G) : LabelledRelGraphRep G n where
  graph := intervalCircle
  s := false
  t := true
  isGnPrime := by
    constructor <;> (try intro v) <;> (try cases v) <;>
      simp only [IsSource, IsSink, intervalCircle, ofSubsingleton, Set.ofPred_true,
        Set.ofPred_false, Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card,
        Fintype.card_unique, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true,
        and_false, or_false, false_or, IsEmpty.forall_iff]
  label := ⟨fun _ ↦ g, fun _ ↦ c⟩

variable (R) in
/-- The monomial `∏_l X_{label l}` of the loop labels of a labelled relative graph. -/
def LabelledRelGraphRep.loopMonomial (D : LabelledRelGraphRep G n) :
    MvPolynomial (ConjClasses G) R :=
  ∏ᶠ l, MvPolynomial.X (D.label.loop l)

variable (R) in
/-- The loop monomial of a class of `𝒢_n'(G)`: isomorphisms carry loop labels to loop labels. -/
def LabelledGnPrime.loopMonomial : LabelledGnPrime G n → MvPolynomial (ConjClasses G) R :=
  Quot.lift (LabelledRelGraphRep.loopMonomial R) fun _ _ ⟨φ, _, _, _, hL⟩ ↦
    (finprod_congr fun l ↦ by rw [hL]).trans (finprod_comp_equiv φ.L)

/-- The loop monomial is multiplicative under concatenation: the loops of `D₁ * D₂` are those of
`D₁` and of `D₂`, with their labels. -/
theorem LabelledRelGraphRep.loopMonomial_isConcat {D₁ D₂ D : LabelledRelGraphRep G n}
    (h : D₁.IsConcat D₂ D) : D.loopMonomial R = D₁.loopMonomial R * D₂.loopMonomial R := by
  obtain ⟨_, _, _, _, eL, -, -, -, -, -, -, -, -, hL⟩ := h
  have := Fintype.ofFinite D₁.graph.L
  have := Fintype.ofFinite D₂.graph.L
  unfold loopMonomial
  rw [← finprod_comp_equiv eL.symm (f := fun l ↦ MvPolynomial.X (D.label.loop l)),
    finprod_eq_prod_of_fintype, Fintype.prod_sum_type, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]
  simp only [hL, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]

variable (R) in
/-- The edge labelled `g` has no loops, so its loop monomial is `1`. -/
theorem LabelledRelGraphRep.loopMonomial_interval (g : G) :
    (interval n g).loopMonomial R = 1 :=
  have : IsEmpty (interval (G := G) n g).graph.L := inferInstanceAs (IsEmpty Empty)
  finprod_of_isEmpty _

variable (G n R) in
/-- The loop monomial `R𝒢_n'(G) → R[X_c : c ∈ ConjClasses G]`, `[D] ↦ ∏_l X_{label l}`: it
respects `[D₁ * D₂] = [D₁][D₂]` and `[E_e] = 1`. -/
def loopMonomialHom : LabelledRelGraphAlgebra G n R →ₐ[R] MvPolynomial (ConjClasses G) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (LabelledGnPrime.loopMonomial R), fun p q h ↦ by
    have hι : ∀ D : LabelledRelGraphRep G n, FreeAlgebra.lift R (LabelledGnPrime.loopMonomial R)
        (FreeAlgebra.ι R (Quot.mk _ D)) = D.loopMonomial R := fun _ ↦ FreeAlgebra.lift_ι_apply _ _
    rcases h with ⟨D₁, D₂, D, hD, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (hι D).trans ((LabelledRelGraphRep.loopMonomial_isConcat hD).trans ?_)
      rw [← hι D₁, ← hι D₂]
      exact (map_mul _ _ _).symm
    · exact (hι _).trans ((LabelledRelGraphRep.loopMonomial_interval R 1).trans (map_one _).symm)⟩

/-- The loop monomial of `[D]`. -/
theorem loopMonomialHom_of (c : LabelledGnPrime G n) :
    loopMonomialHom G n R (LabelledRelGraphAlgebra.of G n R c) = c.loopMonomial R := by
  rw [loopMonomialHom, LabelledRelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

variable (R) in
/-- The loop monomial of the edge with a loop labelled `c` is `X_c`. -/
theorem LabelledRelGraphRep.loopMonomial_edgeCircle (g : G) (c : ConjClasses G) :
    (edgeCircleRep n g c).loopMonomial R = MvPolynomial.X c :=
  have : Unique (edgeCircleRep (G := G) n g c).graph.L := inferInstanceAs (Unique Unit)
  finprod_unique _

variable (R) in
/-- Non-collapse: over a nontrivial ring the edge with a loop labelled `c` is not the unit of
`R𝒢_n'(G)` (its loop monomial is `X_c`, that of `1` is `1`). -/
theorem labelledRelGraphAlgebra_edgeCircle_ne_one [Nontrivial R] (g : G) (c : ConjClasses G) :
    LabelledRelGraphAlgebra.of G n R (Quot.mk _ (edgeCircleRep n g c)) ≠ 1 := fun h ↦ by
  have := (loopMonomialHom_of (R := R) (Quot.mk _ (edgeCircleRep n g c))).symm.trans
    ((congrArg (loopMonomialHom G n R) h).trans (map_one _))
  change (edgeCircleRep n g c).loopMonomial R = 1 at this
  rw [LabelledRelGraphRep.loopMonomial_edgeCircle] at this
  have hd := congrArg MvPolynomial.totalDegree this
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one] at hd
  exact one_ne_zero hd

variable (R) in
/-- Over a nontrivial ring, edges carrying loops with different labels give different elements of
`R𝒢_n'(G)`, whatever the edge labels. -/
theorem labelledRelGraphAlgebra_edgeCircle_injective [Nontrivial R] (g g' : G)
    (c c' : ConjClasses G)
    (h : LabelledRelGraphAlgebra.of G n R (Quot.mk _ (edgeCircleRep n g c)) =
      LabelledRelGraphAlgebra.of G n R (Quot.mk _ (edgeCircleRep n g' c'))) : c = c' := by
  have := (loopMonomialHom_of (R := R) (Quot.mk _ (edgeCircleRep n g c))).symm.trans
    ((congrArg (loopMonomialHom G n R) h).trans (loopMonomialHom_of _))
  change (edgeCircleRep n g c).loopMonomial R = (edgeCircleRep n g' c').loopMonomial R at this
  rwa [LabelledRelGraphRep.loopMonomial_edgeCircle, LabelledRelGraphRep.loopMonomial_edgeCircle,
    MvPolynomial.X_inj] at this

/-- Over a nontrivial ring, `R𝒢_n'(G)` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (LabelledRelGraphAlgebra G n R) :=
  ⟨⟨_, _, labelledRelGraphAlgebra_edgeCircle_ne_one (G := G) (n := n) R 1 (ConjClasses.mk 1)⟩⟩

/-- The product in `G^{ab}` of the edge labels of a labelled relative graph. -/
def LabelledRelGraphRep.edgeProduct (D : LabelledRelGraphRep G n) : Abelianization G :=
  ∏ᶠ e, Abelianization.of (D.label.edge e)

/-- Isomorphic labelled relative graphs have the same edge product. -/
theorem LabelledRelGraphRep.edgeProduct_congr {D D' : LabelledRelGraphRep G n}
    (h : D.Isomorphic D') : D.edgeProduct = D'.edgeProduct := by
  obtain ⟨φ, -, -, hE, -⟩ := h
  unfold edgeProduct
  rw [← finprod_comp_equiv φ.E]
  simp only [hE]

/-- The edge product of a class of `𝒢_n'(G)`. -/
def LabelledGnPrime.edgeProduct : LabelledGnPrime G n → Abelianization G :=
  Quot.lift LabelledRelGraphRep.edgeProduct fun _ _ h ↦ LabelledRelGraphRep.edgeProduct_congr h

/-- The edge product is multiplicative under concatenation: the merged edge carries
`label a₁ * label a₂`, every other edge keeps its label. -/
theorem LabelledRelGraphRep.edgeProduct_isConcat {D₁ D₂ D : LabelledRelGraphRep G n}
    (h : D₁.IsConcat D₂ D) : D.edgeProduct = D₁.edgeProduct * D₂.edgeProduct := by
  classical
  obtain ⟨a₁, a₂, -, eE, -, -, -, -, -, -, -, -, hE, -⟩ := h
  have := Fintype.ofFinite D₁.graph.E
  have := Fintype.ofFinite D₂.graph.E
  have := Fintype.ofFinite D.graph.E
  let F : D₁.graph.E ⊕ D₂.graph.E → Abelianization G :=
    Sum.elim (fun e ↦ .of (D₁.label.edge e)) fun e ↦ .of (D₂.label.edge e)
  have hpair : ∏ a : {a : D₁.graph.E ⊕ D₂.graph.E // ¬(a ≠ .inl a₁ ∧ a ≠ .inr a₂)}, F a =
      F (.inl a₁) * F (.inr a₂) := by
    rw [← Finset.prod_subtype {.inl a₁, .inr a₂} (fun a ↦ by simp; tauto),
      Finset.prod_pair Sum.inl_ne_inr]
  unfold edgeProduct
  rw [← finprod_comp_equiv eE.symm (f := fun e ↦ Abelianization.of (D.label.edge e))]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_option, hE, Equiv.apply_symm_apply,
    Option.elim_none, Option.elim_some, map_mul]
  have hR : (∏ e, Abelianization.of (D₁.label.edge e)) * ∏ e, Abelianization.of (D₂.label.edge e)
      = ∏ a, F a := (Fintype.prod_sum_type F).symm
  have hS : ∏ a : {a : D₁.graph.E ⊕ D₂.graph.E // a ≠ .inl a₁ ∧ a ≠ .inr a₂},
      Abelianization.of (Sum.elim D₁.label.edge D₂.label.edge a.1) =
        ∏ a : {a : D₁.graph.E ⊕ D₂.graph.E // a ≠ .inl a₁ ∧ a ≠ .inr a₂}, F a.1 :=
    Finset.prod_congr rfl fun ⟨a, _⟩ _ ↦ by rcases a with a | a <;> rfl
  rw [hS, hR, ← Fintype.prod_subtype_mul_prod_subtype (fun a ↦ a ≠ .inl a₁ ∧ a ≠ .inr a₂) F,
    hpair]
  exact mul_comm _ _

variable (n) in
/-- The edge labelled `g` has edge product `g` in `G^{ab}`. -/
theorem LabelledRelGraphRep.edgeProduct_interval (g : G) :
    (interval n g).edgeProduct = Abelianization.of g :=
  have : Unique (interval (G := G) n g).graph.E := inferInstanceAs (Unique Unit)
  finprod_unique _

variable (G n R) in
/-- The abelianised edge product `R𝒢_n'(G) → R[G^{ab}]`, `[D] ↦ ∏_e (label e)` in `G^{ab}`: it
respects `[D₁ * D₂] = [D₁][D₂]` and `[E_e] = 1`. -/
def edgeProductHom : LabelledRelGraphAlgebra G n R →ₐ[R] MonoidAlgebra R (Abelianization G) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R
      fun c ↦ MonoidAlgebra.of R (Abelianization G) (LabelledGnPrime.edgeProduct c), fun p q h ↦ by
    have hι : ∀ D : LabelledRelGraphRep G n, FreeAlgebra.lift R
        (fun c ↦ MonoidAlgebra.of R (Abelianization G) (LabelledGnPrime.edgeProduct c))
        (FreeAlgebra.ι R (Quot.mk _ D)) = MonoidAlgebra.of R _ D.edgeProduct :=
      fun _ ↦ FreeAlgebra.lift_ι_apply _ _
    rcases h with ⟨D₁, D₂, D, hD, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (hι D).trans ?_
      rw [LabelledRelGraphRep.edgeProduct_isConcat hD, map_mul, ← hι D₁, ← hι D₂]
      exact (map_mul _ _ _).symm
    · exact (hι _).trans ((congrArg _ ((LabelledRelGraphRep.edgeProduct_interval n 1).trans
        (map_one _))).trans ((map_one _).trans (map_one _).symm))⟩

/-- The abelianised edge product of `[D]`. -/
theorem edgeProductHom_of (c : LabelledGnPrime G n) :
    edgeProductHom G n R (LabelledRelGraphAlgebra.of G n R c) =
      MonoidAlgebra.of R (Abelianization G) c.edgeProduct := by
  rw [edgeProductHom, LabelledRelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

variable (R) in
/-- Over a nontrivial ring, `[E_g] = [E_h]` in `R𝒢_n'(G)` forces `g = h` in `G^{ab}`. -/
theorem labelledRelGraphAlgebra_interval_abelianization_injective [Nontrivial R] (g h : G)
    (H : LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n g)) =
      LabelledRelGraphAlgebra.of G n R (Quot.mk _ (LabelledRelGraphRep.interval n h))) :
    Abelianization.of g = Abelianization.of h := by
  have := (edgeProductHom_of (R := R) (Quot.mk _ (LabelledRelGraphRep.interval n g))).symm.trans
    ((congrArg (edgeProductHom G n R) H).trans (edgeProductHom_of _))
  have := MonoidAlgebra.of_injective this
  change (LabelledRelGraphRep.interval n g).edgeProduct =
    (LabelledRelGraphRep.interval n h).edgeProduct at this
  rwa [LabelledRelGraphRep.edgeProduct_interval, LabelledRelGraphRep.edgeProduct_interval] at this

variable (R) in
/-- `eⁱ ⊗ e_j` goes to the matrix unit `E_{ji}`. -/
theorem dualTensorMatrixEquiv_basis (i j : Fin n) :
    dualTensorMatrixEquiv R n ((Pi.basisFun R (Fin n)).dualBasis i ⊗ₜ Pi.single j 1) =
      Matrix.single j i 1 := by
  ext a b
  simp only [dualTensorMatrixEquiv, dualTensorHomEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearMap.toMatrix'_apply, dualTensorHom_apply,
    Module.Basis.dualBasis_apply, Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne a j with rfl | ha
  · rcases eq_or_ne b i with rfl | hb
    · simp [Matrix.single_apply_same]
    · simp [hb, Matrix.single_apply_of_col_ne _ _ hb.symm]
  · simp [Pi.single_apply, ha, Matrix.single_apply_of_row_ne ha.symm]

variable (R) in
/-- The trace of the matrix of `x ∈ V* ⊗ V` is its contraction `φ ⊗ v ↦ φ(v)`. -/
theorem trace_dualTensorMatrixEquiv (x : Module.Dual R (Fin n → R) ⊗[R] (Fin n → R)) :
    Matrix.trace (dualTensorMatrixEquiv R n x) = contractLeft R (Fin n → R) x := by
  simp only [dualTensorMatrixEquiv, dualTensorHomEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]
  rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace,
    LinearMap.trace_eq_contract_apply]

/-- The edge labelled `g h` is cut into an arc labelled `h` followed by an arc labelled `g`. -/
theorem arcDecomposition_interval_mul (g h : G) :
    ∃ d : (LabelledRelGraphRep.interval n (g * h)).label.ArcDecomposition,
      d.edgeArcs () = [h, g] :=
  ⟨⟨fun _ ↦ [h, g], fun l ↦ Empty.elim l, fun _ ↦ List.cons_ne_nil _ _, fun l ↦ Empty.elim l,
    fun _ ↦ by simp [LabelledRelGraphRep.interval], fun l ↦ Empty.elim l⟩, rfl⟩

/-- Decompositions are not unique: the edge labelled `g` is one arc, or arcs `e` then `g`. -/
theorem arcDecomposition_not_unique (g : G) :
    ∃ d d' : (LabelledRelGraphRep.interval n g).label.ArcDecomposition,
      d.edgeArcs () ≠ d'.edgeArcs () :=
  ⟨⟨fun _ ↦ [g], fun l ↦ Empty.elim l, fun _ ↦ List.cons_ne_nil _ _, fun l ↦ Empty.elim l,
    fun _ ↦ by simp [LabelledRelGraphRep.interval], fun l ↦ Empty.elim l⟩,
    ⟨fun _ ↦ [1, g], fun l ↦ Empty.elim l, fun _ ↦ List.cons_ne_nil _ _, fun l ↦ Empty.elim l,
    fun _ ↦ by simp [LabelledRelGraphRep.interval], fun l ↦ Empty.elim l⟩, by simp⟩

/-- No decomposition cuts an edge into zero arcs. -/
theorem not_arcDecomposition_nil :
    ¬ ∃ d : (LabelledRelGraphRep.interval n (1 : G)).label.ArcDecomposition, d.edgeArcs () = [] :=
  fun ⟨d, hd⟩ ↦ d.edgeArcs_ne_nil () hd

/-- The decomposition with one arc per edge and per loop, the arc of a loop labelled by the
element of its class that `SikoraGraph.Labelling.contract` uses. -/
def SikoraGraph.Labelling.oneArc {D : SikoraGraph} (ℓ : D.Labelling G) : ℓ.ArcDecomposition :=
  ⟨fun e ↦ [ℓ.edge e], fun l ↦ [(ℓ.loop l).exists_rep.choose], fun _ ↦ List.cons_ne_nil _ _,
    fun _ ↦ List.cons_ne_nil _ _, fun _ ↦ by simp,
    fun l ↦ by simpa using (ℓ.loop l).exists_rep.choose_spec⟩

/-- A loop cut into one arc contracts to the trace. -/
theorem sum_oneArc_loop (M : Matrix (Fin n) (Fin n) R) :
    ∑ b : Fin 1 × Bool → Fin n, ∏ i : Fin 1, M (b (i, true)) (b (i, false)) *
      (if b (i, true) = b (finRotate 1 i, false) then 1 else 0) = M.trace := by
  rw [← (Equiv.arrowCongr (Equiv.uniqueProd Bool (Fin 1)).symm (Equiv.refl (Fin n))).sum_comp,
    ← (Equiv.boolArrowEquivProd (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.trace]

/-- The contraction of the one-arc decomposition is `SikoraGraph.Labelling.contract`. -/
theorem SikoraGraph.Labelling.contract_oneArc {D : SikoraGraph} (ℓ : D.Labelling G)
    (ρ : G →* SL(n, R)) (w : D.V → (D.E × Bool → Fin n) → R) :
    ℓ.oneArc.contract ρ w = ℓ.contract ρ w := by
  unfold SikoraGraph.Labelling.ArcDecomposition.contract SikoraGraph.Labelling.contract
  congr 1
  · refine finprod_congr fun l ↦ ?_
    rw [finsum_eq_sum_of_fintype]
    exact sum_oneArc_loop _
  · let eσ : (Σ _ : D.E, Fin 1) ≃ D.E := Equiv.sigmaUnique D.E fun _ ↦ Fin 1
    let ea : (D.E × Bool → Fin n) ≃ ((Σ _ : D.E, Fin 1) × Bool → Fin n) :=
      Equiv.arrowCongr (Equiv.prodCongr eσ.symm (Equiv.refl Bool)) (Equiv.refl _)
    refine (finsum_comp_equiv ea).symm.trans (finsum_congr fun f ↦ ?_)
    congr 1
    · refine (finprod_comp_equiv eσ.symm).symm.trans (finprod_congr fun e ↦ ?_)
      simp [ea, eσ, oneArc]
    · exact finprod_congr fun v ↦ congrArg (w v) (funext fun ⟨e, b⟩ ↦ by cases b <;> rfl)

/-- The edge labelled `g h` cut into an arc labelled `h` followed by an arc labelled `g`. -/
def intervalArcs (g h : G) : (LabelledRelGraphRep.interval n (g * h)).label.ArcDecomposition :=
  ⟨fun _ ↦ [h, g], fun l ↦ (l : Empty).elim, fun _ ↦ List.cons_ne_nil _ _,
    fun l ↦ (l : Empty).elim, fun _ ↦ by simp [LabelledRelGraphRep.interval],
    fun l ↦ (l : Empty).elim⟩

/-- `(Σ _ : Unit, Fin 2) × Bool → Fin n`, the index assignments of two arcs, as four indices. -/
def twoArcsEquiv : ((Σ _ : Unit, Fin 2) × Bool → Fin n) ≃ Fin n × Fin n × Fin n × Fin n where
  toFun a := (a (⟨(), 0⟩, false), a (⟨(), 0⟩, true), a (⟨(), 1⟩, false), a (⟨(), 1⟩, true))
  invFun q p := if p.1.2 = 0 then (bif p.2 then q.2.1 else q.1) else
    (bif p.2 then q.2.2.2 else q.2.2.1)
  left_inv a := by
    funext ⟨⟨⟨⟩, k⟩, b⟩
    fin_cases k <;> cases b <;> rfl
  right_inv q := rfl

/-- The contraction of `E_{gh}` cut into `[h, g]`, with index `j` at the source and `i` at the
sink, is `ρ(gh)_{ij}`: the cut point contracts `ρ(g) ρ(h)`. -/
theorem contract_intervalArcs (ρ : G →* SL(n, R)) (g h : G) (i j : Fin n) :
    (intervalArcs (n := n) g h).contract ρ (fun v f ↦ bif v then (if f ((), true) = i then 1 else 0)
      else (if f ((), false) = j then 1 else 0)) = (ρ (g * h) : Matrix (Fin n) (Fin n) R) i j := by
  unfold SikoraGraph.Labelling.ArcDecomposition.contract
  have : IsEmpty (LabelledRelGraphRep.interval (G := G) n (g * h)).graph.L :=
    inferInstanceAs (IsEmpty Empty)
  rw [finprod_of_isEmpty, one_mul]
  change ∑ᶠ a : (Σ _ : Unit, Fin 2) × Bool → Fin n,
    (∏ᶠ x : Σ _ : Unit, Fin 2,
      (ρ [h, g][x.2] : Matrix (Fin n) (Fin n) R) (a (x, true)) (a (x, false)) *
      if hx : x.2.val + 1 < 2 then
        (if a (x, true) = a (⟨(), ⟨x.2.val + 1, hx⟩⟩, false) then 1 else 0) else 1) *
      ∏ᶠ v : Bool, (bif v then (if a (⟨(), 1⟩, true) = i then 1 else 0)
        else (if a (⟨(), 0⟩, false) = j then 1 else 0)) = _
  rw [← finsum_comp_equiv (twoArcsEquiv (n := n)).symm, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sigma, Fintype.prod_bool, Fin.prod_univ_two,
    Fintype.sum_prod_type]
  simp [twoArcsEquiv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The index assignments of the two ends of three arcs, as six indices `(f₀, t₀, f₁, t₁, f₂, t₂)`
(`fᵢ` at the beginning, `tᵢ` at the end of arc `i`). -/
def sixIdxEquiv : (Fin 3 × Bool → Fin n) ≃ Fin n × Fin n × Fin n × Fin n × Fin n × Fin n where
  toFun x := (x (0, false), x (0, true), x (1, false), x (1, true), x (2, false), x (2, true))
  invFun q p := bif p.2 then ![q.2.1, q.2.2.2.1, q.2.2.2.2.2] p.1
    else ![q.1, q.2.2.1, q.2.2.2.2.1] p.1
  left_inv x := by
    funext ⟨k, b⟩
    fin_cases k <;> cases b <;> rfl
  right_inv q := rfl

/-- A loop cut into three arcs `a`, `b`, `c` contracts to `tr(C B A)`: the cut points join the end
of each arc to the beginning of the next, cyclically. -/
theorem sum_threeArcs_loop (ρ : G →* SL(n, R)) (L : List G) (a b c : G) (hL : L = [a, b, c]) :
    ∑ x : Fin L.length × Bool → Fin n, ∏ i,
      (ρ L[i] : Matrix (Fin n) (Fin n) R) (x (i, true)) (x (i, false)) *
        (if x (i, true) = x (finRotate _ i, false) then 1 else 0) =
      Matrix.trace (ρ (c * b * a) : Matrix (Fin n) (Fin n) R) := by
  subst hL
  refine (Equiv.sum_comp (sixIdxEquiv (n := n)).symm _).symm.trans ?_
  change ∑ q : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n, ∏ i : Fin 3,
      (ρ [a, b, c][i] : Matrix (Fin n) (Fin n) R) (sixIdxEquiv.symm q (i, true))
        (sixIdxEquiv.symm q (i, false)) *
      (if sixIdxEquiv.symm q (i, true) = sixIdxEquiv.symm q (finRotate 3 i, false) then 1
        else 0) = _
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  have e : ∀ (q : Fin n × Fin n × Fin n × Fin n × Fin n × Fin n),
      sixIdxEquiv.symm q (0, false) = q.1 ∧ sixIdxEquiv.symm q (0, true) = q.2.1 ∧
      sixIdxEquiv.symm q (1, false) = q.2.2.1 ∧ sixIdxEquiv.symm q (1, true) = q.2.2.2.1 ∧
      sixIdxEquiv.symm q (2, false) = q.2.2.2.2.1 ∧ sixIdxEquiv.symm q (2, true) = q.2.2.2.2.2 :=
    fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Fin.prod_univ_three, Fintype.sum_prod_type, h0, h1, h2, fun q ↦ (e q).1,
    fun q ↦ (e q).2.1, fun q ↦ (e q).2.2.1, fun q ↦ (e q).2.2.2.1, fun q ↦ (e q).2.2.2.2.1,
    fun q ↦ (e q).2.2.2.2.2]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Matrix.trace, Matrix.mul_apply,
    Finset.sum_mul, Matrix.SpecialLinearGroup.coe_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The bare loop cut into three arcs `[a, b, c]` contracts to `tr ρ(c b a)`: later arcs on the
left, as in the label of an edge. -/
theorem contract_loop_threeArcs (ρ : G →* SL(n, R)) (C : ConjClasses G)
    (d : (circleLabelledRep n C).label.ArcDecomposition) (a b c : G) (hd : d.loopArcs () = [a, b, c])
    (w : (circleLabelledRep (G := G) n C).graph.V → ((circleLabelledRep (G := G) n C).graph.E × Bool → Fin n) → R) :
    d.contract ρ w = Matrix.trace (ρ (c * b * a) : Matrix (Fin n) (Fin n) R) := by
  have : IsEmpty (circleLabelledRep (G := G) n C).graph.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (circleLabelledRep (G := G) n C).graph.E := inferInstanceAs (IsEmpty Empty)
  have : Unique (circleLabelledRep (G := G) n C).graph.L := inferInstanceAs (Unique Unit)
  unfold SikoraGraph.Labelling.ArcDecomposition.contract
  simp only [finprod_unique, finprod_of_isEmpty, finsum_unique, mul_one, finsum_eq_sum_of_fintype]
  exact sum_threeArcs_loop ρ _ a b c hd

/-- Conjugate elements have the same `SL_n`-trace. -/
theorem trace_sl_conj (ρ : G →* SL(n, R)) {a b : G} (h : IsConj a b) :
    Matrix.trace (ρ a : Matrix (Fin n) (Fin n) R) =
      Matrix.trace (ρ b : Matrix (Fin n) (Fin n) R) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul ρ, inv_mul_cancel,
    map_one, Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- The contraction is invariant under a label-preserving isomorphism carrying vertex tensors to
vertex tensors. -/
theorem contract_congr {D D' : SikoraGraph} (φ : SikoraGraph.Iso D D') (ℓ : D.Labelling G)
    (ℓ' : D'.Labelling G) (hE : ∀ e, ℓ'.edge (φ.E e) = ℓ.edge e)
    (hL : ∀ l, ℓ'.loop (φ.L l) = ℓ.loop l) (ρ : G →* SL(n, R))
    (w : D.V → (D.E × Bool → Fin n) → R) (w' : D'.V → (D'.E × Bool → Fin n) → R)
    (hw : ∀ v f, w' (φ.V v) (fun h ↦ f (φ.E.symm h.1, h.2)) = w v f) :
    ℓ'.contract ρ w' = ℓ.contract ρ w := by
  unfold SikoraGraph.Labelling.contract
  congr 1
  · exact (finprod_comp_equiv φ.L).symm.trans (finprod_congr fun l ↦
      congrArg (fun c : ConjClasses G ↦
        Matrix.trace (ρ c.exists_rep.choose : Matrix (Fin n) (Fin n) R)) (hL l))
  · refine (finsum_comp_equiv (⟨fun f h ↦ f (φ.E.symm h.1, h.2), fun f h ↦ f (φ.E h.1, h.2),
      fun f ↦ by funext h; simp, fun f ↦ by funext h; simp⟩ :
        (D.E × Bool → Fin n) ≃ (D'.E × Bool → Fin n))).symm.trans
      (finsum_congr fun f ↦ ?_)
    simp only [Equiv.coe_fn_mk]
    congr 1
    · exact (finprod_comp_equiv φ.E).symm.trans
        (finprod_congr fun e ↦ by simp only [hE, Equiv.symm_apply_apply])
    · exact (finprod_comp_equiv φ.V).symm.trans (finprod_congr fun v ↦ hw v f)

/-- Vertex tensors are carried to vertex tensors by an isomorphism. -/
theorem vertexTensor_congr {D D' : SikoraGraph} (φ : SikoraGraph.Iso D D') (v : D.V)
    (f : D.E × Bool → Fin n) :
    D'.vertexTensor R n (φ.V v) (fun h ↦ f (φ.E.symm h.1, h.2)) = D.vertexTensor R n v f := by
  have hv : ∀ e b, D'.vertexOf (φ.E e, b) = φ.V (D.vertexOf (e, b)) := fun e b ↦ by
    cases b
    exacts [φ.src_comm e, φ.tgt_comm e]
  have hidx : ∀ e b, D'.incidenceIndex (φ.E e, b) = D.incidenceIndex (e, b) :=
    fun e b ↦ φ.index_comm (e, b)
  unfold SikoraGraph.vertexTensor
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  congr 1
  · exact propext ⟨fun ⟨e', he'⟩ ↦ ⟨φ.E.symm e', φ.V.injective (by
      rw [← hv, Equiv.apply_symm_apply, he'])⟩, fun ⟨e, he⟩ ↦ ⟨φ.E e, by rw [hv, he]⟩⟩
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine propext ⟨fun H e he ↦ ?_, fun H e' he' ↦ ?_⟩
    · obtain ⟨k, hk, hf⟩ := H (φ.E e) (by rw [hv, he])
      exact ⟨k, (hidx e b).symm.trans hk, by simpa only [Equiv.symm_apply_apply] using hf⟩
    · obtain ⟨k, hk, hf⟩ := H (φ.E.symm e')
        (φ.V.injective (by rw [← hv, Equiv.apply_symm_apply, he']))
      exact ⟨k, by rw [← hk, ← hidx, Equiv.apply_symm_apply], hf⟩

/-- `θ` does not depend on the representative. -/
theorem LabelledGraphRep.tensorEval_congr (ρ : G →* SL(n, R)) {D D' : LabelledGraphRep G n}
    (h : D.Isomorphic D') : D.tensorEval ρ = D'.tensorEval ρ := by
  obtain ⟨φ, hE, hL⟩ := h
  exact (contract_congr φ D.label D'.label hE hL ρ _ _ fun v f ↦ vertexTensor_congr φ v f).symm

/-- `θ` of the class of a labelled graph is computed by the graph itself. -/
theorem LabelledGn.tensorEval_mk (ρ : G →* SL(n, R)) (D : LabelledGraphRep G n) :
    LabelledGn.tensorEval ρ (Quot.mk _ D) = D.tensorEval ρ := by
  have key : ∀ a b : LabelledGraphRep G n, Relation.EqvGen LabelledGraphRep.Isomorphic a b →
      a.tensorEval ρ = b.tensorEval ρ := by
    intro a b h
    induction h with
    | rel _ _ h => exact LabelledGraphRep.tensorEval_congr ρ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eqvGen_exact (Quot.out_eq _))

/-- `Θ` does not depend on the representative. -/
theorem LabelledRelGraphRep.tensorEval_congr (ρ : G →* SL(n, R))
    {D D' : LabelledRelGraphRep G n} (h : D.Isomorphic D') : D.tensorEval ρ = D'.tensorEval ρ := by
  obtain ⟨φ, hs, ht, hE, hL⟩ := h
  ext i j
  refine (contract_congr φ D.label D'.label hE hL ρ _ _ fun v f ↦ ?_).symm
  have h1 : (φ.V v = D'.s) = (v = D.s) := by rw [← hs, Equiv.apply_eq_iff_eq]
  have h2 : (φ.V v = D'.t) = (v = D.t) := by rw [← ht, Equiv.apply_eq_iff_eq]
  congr 1
  · congr 1
    refine propext ⟨fun H e he ↦ ?_, fun H e' he' ↦ H (φ.E.symm e') (φ.V.injective (by
      rw [← φ.src_comm, Equiv.apply_symm_apply, he', hs]))⟩
    simpa only [Equiv.symm_apply_apply] using H (φ.E e) (by rw [φ.src_comm, he, hs])
  · congr 1
    · congr 1
      refine propext ⟨fun H e he ↦ ?_, fun H e' he' ↦ H (φ.E.symm e') (φ.V.injective (by
        rw [← φ.tgt_comm, Equiv.apply_symm_apply, he', ht]))⟩
      simpa only [Equiv.symm_apply_apply] using H (φ.E e) (by rw [φ.tgt_comm, he, ht])
    · exact vertexTensor_congr φ v f

/-- `Θ` of the class of a labelled relative graph is computed by the graph itself. -/
theorem LabelledGnPrime.tensorEval_mk (ρ : G →* SL(n, R)) (D : LabelledRelGraphRep G n) :
    LabelledGnPrime.tensorEval ρ (Quot.mk _ D) = D.tensorEval ρ := by
  have key : ∀ a b : LabelledRelGraphRep G n, Relation.EqvGen LabelledRelGraphRep.Isomorphic a b →
      a.tensorEval ρ = b.tensorEval ρ := by
    intro a b h
    induction h with
    | rel _ _ h => exact LabelledRelGraphRep.tensorEval_congr ρ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eqvGen_exact (Quot.out_eq _))

/-- `θ` of the loop labelled by the class of `a` is the character `tr ρ(a)`. -/
theorem LabelledGn.tensorEval_circle (ρ : G →* SL(n, R)) (a : G) :
    LabelledGn.tensorEval ρ (Quot.mk _ (circleLabelledRep n (ConjClasses.mk a))) =
      Matrix.trace (ρ a : Matrix (Fin n) (Fin n) R) := by
  have : IsEmpty (circleLabelledRep (G := G) n (.mk a)).graph.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (circleLabelledRep (G := G) n (.mk a)).graph.E := inferInstanceAs (IsEmpty Empty)
  have : Unique (circleLabelledRep (G := G) n (.mk a)).graph.L := inferInstanceAs (Unique Unit)
  rw [LabelledGn.tensorEval_mk]
  simp only [LabelledGraphRep.tensorEval, SikoraGraph.Labelling.contract, finprod_of_isEmpty,
    finprod_unique, finsum_unique, mul_one]
  exact trace_sl_conj ρ (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mk a).exists_rep.choose_spec)

/-- `θ` of the empty graph is `1`. -/
theorem LabelledGn.tensorEval_empty (ρ : G →* SL(n, R)) :
    LabelledGn.tensorEval ρ (Quot.mk _ (emptyLabelledRep n)) = 1 := by
  have : IsEmpty (emptyLabelledRep (G := G) n).graph.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyLabelledRep (G := G) n).graph.E := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyLabelledRep (G := G) n).graph.L := inferInstanceAs (IsEmpty Empty)
  rw [LabelledGn.tensorEval_mk]
  simp only [LabelledGraphRep.tensorEval, SikoraGraph.Labelling.contract, finprod_of_isEmpty,
    finsum_unique, mul_one]

open scoped Classical in
/-- `Θ` of the edge labelled `g` is the matrix `ρ(g)`. -/
theorem LabelledGnPrime.tensorEval_interval (ρ : G →* SL(n, R)) (g : G) :
    LabelledGnPrime.tensorEval ρ (Quot.mk _ (LabelledRelGraphRep.interval n g)) =
      (ρ g : Matrix (Fin n) (Fin n) R) := by
  rw [LabelledGnPrime.tensorEval_mk]
  have : IsEmpty (LabelledRelGraphRep.interval (G := G) n g).graph.L :=
    inferInstanceAs (IsEmpty Empty)
  have : Unique (LabelledRelGraphRep.interval (G := G) n g).graph.E :=
    inferInstanceAs (Unique Unit)
  have hsrc : ∀ e, (LabelledRelGraphRep.interval (G := G) n g).graph.src e =
      (LabelledRelGraphRep.interval (G := G) n g).s := fun _ ↦ rfl
  have htgt : ∀ e, (LabelledRelGraphRep.interval (G := G) n g).graph.tgt e =
      (LabelledRelGraphRep.interval (G := G) n g).t := fun _ ↦ rfl
  have hlab : ∀ e, (LabelledRelGraphRep.interval (G := G) n g).label.edge e = g := fun _ ↦ rfl
  have : Fintype (LabelledRelGraphRep.interval (G := G) n g).graph.V :=
    inferInstanceAs (Fintype Bool)
  have hts : (LabelledRelGraphRep.interval (G := G) n g).t ≠
      (LabelledRelGraphRep.interval (G := G) n g).s :=
    fun h ↦ Bool.noConfusion (h : (true : Bool) = false)
  have hst : (LabelledRelGraphRep.interval (G := G) n g).s ≠
      (LabelledRelGraphRep.interval (G := G) n g).t :=
    fun h ↦ Bool.noConfusion (h : (false : Bool) = true)
  have hV : (Finset.univ : Finset (LabelledRelGraphRep.interval (G := G) n g).graph.V) =
      {(LabelledRelGraphRep.interval (G := G) n g).s,
        (LabelledRelGraphRep.interval (G := G) n g).t} :=
    (Finset.eq_univ_iff_forall.2 fun b ↦ by
      cases b
      exacts [Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]).symm
  ext i j
  simp only [LabelledRelGraphRep.tensorEval, Matrix.of_apply, SikoraGraph.Labelling.contract,
    finprod_of_isEmpty, one_mul, finprod_unique, hlab]
  rw [finsum_eq_single _ (fun h : _ × Bool ↦ bif h.2 then i else j)]
  · rw [finprod_eq_prod_of_fintype, hV, Finset.prod_pair hst]
    simp [hsrc, htgt, hts]
  · intro f hf
    have key : f (default, true) ≠ i ∨ f (default, false) ≠ j := by
      by_contra H
      refine hf (funext fun ⟨e, b⟩ ↦ ?_)
      obtain rfl := Subsingleton.elim e default
      cases b
      exacts [not_not.1 fun h ↦ H (.inr h), not_not.1 fun h ↦ H (.inl h)]
    rw [finprod_eq_prod_of_fintype, hV, Finset.prod_pair hst]
    rcases key with h | h <;> simp [hsrc, htgt, hts, Unique.forall_iff, h]

/-- Incidence numbering of the theta graph with two edges. -/
theorem thetaBij (v : Bool) : Set.BijOn (fun h : Fin 2 × Bool => h.1.val + 1)
    {h | (bif h.2 then (fun _ : Fin 2 => true) h.1 else (fun _ : Fin 2 => false) h.1) = v}
    (Set.Icc 1 {h : Fin 2 × Bool |
      (bif h.2 then (fun _ : Fin 2 => true) h.1 else (fun _ : Fin 2 => false) h.1) = v}.ncard) := by
  have hS : {h : Fin 2 × Bool |
      (bif h.2 then (fun _ : Fin 2 => true) h.1 else (fun _ : Fin 2 => false) h.1) = v} =
      {h | h.2 = v} := by
    ext ⟨e, b⟩; cases b <;> cases v <;> simp
  rw [hS]
  have hc : {h : Fin 2 × Bool | h.2 = v}.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card']; cases v <;> rfl
  rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, b⟩ -
    simp only [Set.mem_Icc]; omega
  · rintro ⟨e, b⟩ hb ⟨e', b'⟩ hb' h
    simp only [Set.mem_ofPred_eq] at hb hb' h
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext (by omega), hb.trans hb'.symm⟩
  · intro k hk
    simp only [Set.mem_Icc] at hk
    exact ⟨(⟨k - 1, by omega⟩, v), rfl, by simp; omega⟩

/-- The theta graph: one 2-valent source, one 2-valent sink, two edges. -/
def thetaGraph : SikoraGraph :=
  SikoraGraph.mk Bool (Fin 2) Empty (fun _ => false) (fun _ => true) (fun h => h.1.val + 1) thetaBij

/-- The theta graph lies in `𝒢_2`. -/
theorem thetaGraph_isGn : thetaGraph.IsGn 2 := by
  intro v
  cases v
  · left
    refine ⟨?_, fun _ h => Bool.noConfusion h⟩
    show {e : Fin 2 | false = false}.ncard = 2
    simp
  · right
    refine ⟨?_, fun _ h => Bool.noConfusion h⟩
    show {e : Fin 2 | true = true}.ncard = 2
    simp

/-- M8 killer: at the 2-valent source of the theta graph, the index assignment `(1, 0)` on the
half-edges numbered `1, 2` is the odd permutation, coefficient `ε(swap) = -1`. -/
theorem vertexTensor_theta_swap :
    thetaGraph.vertexTensor R 2 false (fun h : Fin 2 × Bool ↦ if h.1 = 0 then 1 else 0) = -1 := by
  classical
  simp [SikoraGraph.vertexTensor, thetaGraph, SikoraGraph.vertexOf, Fin.exists_fin_two,
    Fin.forall_fin_two]
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp

/-- The theta graph with both edges labelled `g`. -/
def thetaRep (g : G) : LabelledGraphRep G 2 :=
  ⟨thetaGraph, thetaGraph_isGn, ⟨fun _ ↦ g, fun l ↦ (l : Empty).elim⟩⟩

/-- The coefficient of the alternating tensor for `n = 2`. -/
theorem permSum_two (a b : Fin 2)
    (inst : ∀ x : Equiv.Perm (Fin 2), Decidable (a = x 0 ∧ b = x 1)) :
    (∑ x : Equiv.Perm (Fin 2),
      @ite R (a = x 0 ∧ b = x 1) (inst x) (((Equiv.Perm.sign x : ℤˣ) : ℤ) : R) 0) =
      if a = b then 0 else if a = 0 then 1 else -1 := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  fin_cases a <;> fin_cases b <;> simp

/-- `θ` of the theta graph whose two edges carry `ρ(g) = [[0, 1], [-1, 0]]`, which sends the
index at the beginning of each edge to the other index at its end (the odd permutation): the two
surviving states carry `ε(σ) ε(swap ∘ σ) = -1` and the entries `1 · (-1)`, so `θ = 2` (it would
be `-2` without the signs). -/
theorem tensorEval_theta_swap (ρ : G →* SL(2, R)) (g : G)
    (hg : (ρ g : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0]) : (thetaRep g).tensorEval ρ = 2 := by
  unfold LabelledGraphRep.tensorEval
  simp [thetaRep, thetaGraph, SikoraGraph.Labelling.contract, finprod_of_isEmpty,
    finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, SikoraGraph.vertexTensor,
    SikoraGraph.vertexOf, hg]
  simp only [permSum_two]
  rw [Finset.sum_eq_add (fun p ↦ bif p.2 then Equiv.swap 0 1 p.1 else p.1)
    (fun p ↦ bif p.2 then p.1 else Equiv.swap (0 : Fin 2) 1 p.1) ?ne ?zero (by simp) (by simp)]
  · simp
    norm_num
  case ne =>
    intro h
    have := congr_fun h (0, true)
    simp at this
  case zero =>
    intro f _ hf
    obtain ⟨h0, h1⟩ := hf
    have key : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases key (f (0, false)) with a | a <;> rcases key (f (1, false)) with b | b <;>
      rcases key (f (0, true)) with c | c <;> rcases key (f (1, true)) with d | d
    all_goals first
      | (exfalso; apply h0; funext p
         rcases p with ⟨e, (_ | _)⟩ <;> fin_cases e <;> simp [a, b, c, d] <;> done)
      | (exfalso; apply h1; funext p
         rcases p with ⟨e, (_ | _)⟩ <;> fin_cases e <;> simp [a, b, c, d] <;> done)
      | simp [a, b, c, d]

variable (R) in
/-- The theta graph with both edges labelled `g` has label monomial `X_{inr g} ^ 2`. -/
theorem LabelledGraphRep.labelMonomial_theta (g : G) :
    (thetaRep g).labelMonomial R = MvPolynomial.X (.inr g) ^ 2 := by
  have : IsEmpty (thetaRep g).graph.L := inferInstanceAs (IsEmpty Empty)
  unfold labelMonomial
  rw [finprod_of_isEmpty, one_mul]
  change ∏ᶠ _ : Fin 2, (MvPolynomial.X (Sum.inr g) : MvPolynomial (ConjClasses G ⊕ G) R) = _
  rw [finprod_eq_prod_of_fintype, Fin.prod_const]

variable (R) in
/-- Over a nontrivial ring, theta graphs with different edge labels give different elements of
`R𝒢_2(G)`. -/
theorem labelledGraphAlgebra_theta_injective [Nontrivial R] (g h : G)
    (H : LabelledGraphAlgebra.of G 2 R (Quot.mk _ (thetaRep g)) =
      LabelledGraphAlgebra.of G 2 R (Quot.mk _ (thetaRep h))) : g = h := by
  have := (labelMonomialHom_of (R := R) (Quot.mk _ (thetaRep g))).symm.trans
    ((congrArg (labelMonomialHom G 2 R) H).trans (labelMonomialHom_of _))
  change (thetaRep g).labelMonomial R = (thetaRep h).labelMonomial R at this
  rw [LabelledGraphRep.labelMonomial_theta, LabelledGraphRep.labelMonomial_theta,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_eq_monomial_iff] at this
  rcases this with ⟨hs, -⟩ | ⟨h1, -⟩
  · exact Sum.inr_injective (Finsupp.single_left_injective two_ne_zero hs)
  · exact absurd h1 one_ne_zero

section Realization

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- Isomorphic labelled graphs have the same realised map, up to the isomorphism. -/
theorem SikoraGraph.Labelling.realizeMap_comp {D D' : SikoraGraph} (φ : SikoraGraph.Iso D D')
    (ℓ : D.Labelling (FundamentalGroup X x₀))
    (ℓ' : D'.Labelling (FundamentalGroup X x₀)) (hE : ∀ e, ℓ'.edge (φ.E e) = ℓ.edge e)
    (hL : ∀ l, ℓ'.loop (φ.L l) = ℓ.loop l) : ℓ'.realizeMap.comp φ.realize = ℓ.realizeMap := by
  ext x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, τ⟩ | ⟨l, τ⟩
    · rfl
    · exact congrArg (fun γ : FundamentalGroup X x₀ ↦
        (Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ)) τ)
        (hE e)
    · exact congrArg (fun c : ConjClasses (FundamentalGroup X x₀) ↦
        (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
          (FundamentalGroup.toPath c.exists_rep.choose)) τ) (hL l)

/-- The realisation does not depend on the representative of a class of `𝒢_n(π₁(X, x₀))`. -/
theorem LabelledGn.realize_mk (D : LabelledGraphRep (FundamentalGroup X x₀) n) :
    LabelledGn.realize n (Quot.mk _ D) = Quot.mk _ D.realize := by
  have key : ∀ a b : LabelledGraphRep (FundamentalGroup X x₀) n,
      Relation.EqvGen LabelledGraphRep.Isomorphic a b →
      (Quot.mk _ a.realize : GraphIn X n) = Quot.mk _ b.realize := by
    intro a b h
    induction h with
    | rel _ _ h =>
      obtain ⟨φ, hE, hL⟩ := h
      exact Quot.sound ⟨φ, (SikoraGraph.Labelling.realizeMap_comp φ _ _ hE hL).symm ▸
        ContinuousMap.Homotopic.refl _⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eqvGen_exact (Quot.out_eq _))

/-- The loop labelled by the class `c` realises to `L_γ` for the element `γ` of `c` chosen by the
realisation (`op γ` in the field's `π₁(X, x₀)`). -/
theorem LabelledGn.realize_circle (c : ConjClasses (FundamentalGroup X x₀)) :
    LabelledGn.realize n (Quot.mk _ (circleLabelledRep n c)) =
      loopGraph n (MulOpposite.op c.exists_rep.choose) := by
  rw [LabelledGn.realize_mk]
  refine congrArg (Quot.mk _) ?_
  simp only [LabelledGraphRep.realize, circleLabelledRep]
  congr 1
  ext x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, τ⟩ | ⟨l, τ⟩
    exacts [v.elim, e.elim, rfl]

/-- The circle labelled by the conjugacy class of `1` realises to `L_1`, the constant loop
class. -/
theorem LabelledGn.realize_circle_one :
    LabelledGn.realize n (Quot.mk _ (circleLabelledRep n (ConjClasses.mk
      (1 : FundamentalGroup X x₀)))) =
      loopGraph n (1 : FundamentalGroup.Concat X x₀) := by
  rw [LabelledGn.realize_circle, ← MulOpposite.op_one]
  congr 2
  exact isConj_one_right.1 (ConjClasses.mk_eq_mk_iff_isConj.1
    (ConjClasses.mk (1 : FundamentalGroup X x₀)).exists_rep.choose_spec.symm)

/-- Isomorphic labelled relative graphs have the same realised map, up to the isomorphism. -/
theorem LabelledRelGraphRep.realizeMap_comp
    {D D' : LabelledRelGraphRep (FundamentalGroup X x₀) n}
    (φ : SikoraGraph.Iso D.graph D'.graph) (hs : φ.V D.s = D'.s) (ht : φ.V D.t = D'.t)
    (hE : ∀ e, D'.label.edge (φ.E e) = D.label.edge e)
    (hL : ∀ l, D'.label.loop (φ.L l) = D.label.loop l) :
    D'.realizeMap.comp φ.realize = D.realizeMap := by
  have hh : ∀ v, D'.height (φ.V v) = D.height v := fun v ↦ by
    have e1 : φ.V v = D'.s ↔ v = D.s := by rw [← hs, φ.V.apply_eq_iff_eq]
    have e2 : φ.V v = D'.t ↔ v = D.t := by rw [← ht, φ.V.apply_eq_iff_eq]
    unfold height
    by_cases h1 : v = D.s
    · rw [if_pos h1, if_pos (e1.2 h1)]
    · rw [if_neg h1, if_neg (mt e1.1 h1)]
      by_cases h2 : v = D.t
      · rw [if_pos h2, if_pos (e2.2 h2)]
      · rw [if_neg h2, if_neg (mt e2.1 h2)]
  ext1 x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, τ⟩ | ⟨l, τ⟩
    · exact Prod.ext rfl (hh v)
    · refine Prod.ext (congrArg (fun γ : FundamentalGroup X x₀ ↦
        (Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ)) τ)
        (hE e)) (Subtype.ext ?_)
      change (1 - (τ : ℝ)) * D'.height (D'.graph.src (φ.E e)) +
          (τ : ℝ) * D'.height (D'.graph.tgt (φ.E e)) =
        (1 - (τ : ℝ)) * D.height (D.graph.src e) + (τ : ℝ) * D.height (D.graph.tgt e)
      rw [φ.src_comm, φ.tgt_comm, hh, hh]
    · exact Prod.ext (congrArg (fun c : ConjClasses (FundamentalGroup X x₀) ↦
        (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
          (FundamentalGroup.toPath c.exists_rep.choose)) τ) (hL l)) rfl

/-- The relative realisation does not depend on the representative of a class. -/
theorem LabelledGnPrime.realize_mk (D : LabelledRelGraphRep (FundamentalGroup X x₀) n) :
    LabelledGnPrime.realize n (Quot.mk _ D) = Quot.mk _ D.realize := by
  have key : ∀ a b : LabelledRelGraphRep (FundamentalGroup X x₀) n,
      Relation.EqvGen LabelledRelGraphRep.Isomorphic a b →
      (Quot.mk _ a.realize : RelGraphIn X x₀ n) = Quot.mk _ b.realize := by
    intro a b h
    induction h with
    | rel _ _ h =>
      obtain ⟨φ, hs, ht, hE, hL⟩ := h
      exact Quot.sound ⟨φ, (LabelledRelGraphRep.realizeMap_comp φ hs ht hE hL).symm ▸
        ContinuousMap.HomotopicRel.refl _⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eqvGen_exact (Quot.out_eq _))

/-- The edge labelled `γ` realises to `E_{op γ}`, `op γ` being `γ` in the field's `π₁(X, x₀)`. -/
theorem LabelledGnPrime.realize_interval (γ : FundamentalGroup X x₀) :
    LabelledGnPrime.realize n (Quot.mk _ (LabelledRelGraphRep.interval n γ)) =
      edgeGraph n (MulOpposite.op γ) := by
  have h0 : (LabelledRelGraphRep.interval n γ).height false = 0 := if_pos rfl
  have h1 : (LabelledRelGraphRep.interval n γ).height true = 1 :=
    (if_neg (by decide : (true : Bool) ≠ false)).trans (if_pos rfl)
  rw [LabelledGnPrime.realize_mk]
  refine congrArg (Quot.mk _) ?_
  simp only [LabelledRelGraphRep.realize]
  congr 1
  ext1 x
  induction x using Quot.ind with
  | mk c =>
    rcases c with v | ⟨e, τ⟩ | ⟨l, τ⟩
    · refine Prod.ext rfl ?_
      change LabelledRelGraphRep.height _ v = bif v then 1 else 0
      cases v
      exacts [h0, h1]
    · refine Prod.ext rfl (Subtype.ext ?_)
      change (1 - (τ : ℝ)) * (LabelledRelGraphRep.interval n γ).height false +
        (τ : ℝ) * (LabelledRelGraphRep.interval n γ).height true = τ
      simp [h0, h1]
    · exact l.elim

/-- The path in `X` traced by an edge `e` of a realised labelled relative graph: the cell of `e`
in `|D|`, mapped by the realisation and projected to `X`. -/
def LabelledRelGraphRep.edgePath (D : LabelledRelGraphRep (FundamentalGroup X x₀) n)
    (e : D.graph.E) : Path x₀ x₀ where
  toFun τ := (D.realizeMap (Quot.mk _ (.inr (.inl (e, τ))))).1
  continuous_toFun := continuous_fst.comp (D.realizeMap.continuous.comp
    (continuous_quot_mk.comp (continuous_inr.comp (continuous_inl.comp
      (continuous_const.prodMk continuous_id)))))
  source' := (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
    (FundamentalGroup.toPath (D.label.edge e))).source
  target' := (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
    (FundamentalGroup.toPath (D.label.edge e))).target

/-- Product order of the realisation: the edge labelled `[p] [q]` runs along `q` and then `p`, up to
homotopy rel endpoints, matching its decomposition into arcs `[[q], [p]]`
(`arcDecomposition_interval_mul`) and the merged edge of a concatenation (`isConcat_interval`). -/
theorem LabelledRelGraphRep.edgePath_interval_mul (p q : Path x₀ x₀) :
    ((LabelledRelGraphRep.interval n (FundamentalGroup.fromPath ⟦p⟧ *
      FundamentalGroup.fromPath ⟦q⟧)).edgePath ()).Homotopic (q.trans p) :=
  Quotient.exact (s := Path.Homotopic.setoid x₀ x₀) (Quotient.out_eq _)

end Realization

variable (R n) in
/-- `[e₁, …, e_n] = 1`. -/
theorem bracket_basisFun : bracket R n (Pi.basisFun R (Fin n)) = 1 :=
  Module.Basis.det_self _

/-- `[v₁, …, v_n]` is the determinant of the matrix with columns `v₁, …, v_n`. -/
theorem bracket_eq_det (v : Fin n → Fin n → R) :
    bracket R n v = Matrix.det (Matrix.of fun i j ↦ v j i) := by
  rw [bracket, Module.Basis.det_apply]
  congr 1

variable (R n) in
/-- `[e¹, …, eⁿ]* = 1`. -/
theorem dualBracket_dualBasis : dualBracket R n (Pi.basisFun R (Fin n)).dualBasis = 1 :=
  Module.Basis.det_self _

/-- `[φ₁, …, φ_n]*` is the determinant of the matrix `(φ_j(e_i))`. -/
theorem dualBracket_eq_det (φ : Fin n → Module.Dual R (Fin n → R)) :
    dualBracket R n φ = Matrix.det (Matrix.of fun i j ↦ φ j (Pi.single i 1)) := by
  rw [dualBracket, Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

/-- A finite criterion for the incidence-numbering axiom at one vertex: the incidences at the
vertex (those satisfying `p`) number `N`, and `idx` maps them into `[1, N]` injectively and onto. -/
theorem bijOn_of_forall {E : Type} (idx : E × Bool → ℕ) (p : E × Bool → Prop) (N : ℕ)
    (hN : {h | p h}.ncard = N) (h1 : ∀ h, p h → 1 ≤ idx h ∧ idx h ≤ N)
    (h2 : ∀ a b, p a → p b → idx a = idx b → a = b)
    (h3 : ∀ k ∈ Finset.Icc 1 N, ∃ h, p h ∧ idx h = k) :
    Set.BijOn idx {h | p h} (Set.Icc 1 {h | p h}.ncard) := by
  rw [hN]
  refine ⟨fun h hh ↦ h1 h hh, fun a ha b hb hab ↦ h2 a b ha hb hab, fun k hk ↦ ?_⟩
  obtain ⟨h, hp, hk'⟩ := h3 k (Finset.mem_Icc.2 (Set.mem_Icc.1 hk))
  exact ⟨h, hp, hk'⟩

/-- The upper unipotent `U = [[1, 1], [0, 1]] ∈ SL(2, ℚ)`. -/
def upperUni : SL(2, ℚ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The lower unipotent `L = [[1, 0], [1, 1]] ∈ SL(2, ℚ)`. -/
def lowerUni : SL(2, ℚ) := ⟨!![1, 0; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The rotation `[[0, 1], [-1, 0]] ∈ SL(2, ℚ)` of `tensorEval_theta_swap`. -/
def swapMat : SL(2, ℚ) := ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two_of]⟩

/-- `U` and `L` do not commute: `(U L)₀₀ = 2` but `(L U)₀₀ = 1`. -/
theorem upperUni_mul_lowerUni_ne : upperUni * lowerUni ≠ lowerUni * upperUni := by
  intro h
  have h' : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![1, 0; 1, 1] =
      !![1, 0; 1, 1] * !![1, 1; 0, 1] := congrArg Subtype.val h
  have h00 := congrFun (congrFun h' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- `U ≠ 1`: its `(0, 1)` entry is `1`. -/
theorem upperUni_ne_one : upperUni ≠ 1 := by
  intro h
  have h01 := congrArg (fun m : SL(2, ℚ) ↦ (m : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  simp [upperUni] at h01

/-- The theta graph with a loop: the 2-valent source `false`, the 2-valent sink `true`, two edges
and one loop (`thetaGraph ⊔ S¹`); an element of `𝒢_2`. -/
def thetaCircle : SikoraGraph :=
  SikoraGraph.mk Bool (Fin 2) Unit (fun _ => false) (fun _ => true) (fun h => h.1.val + 1) thetaBij

/-- `thetaCircle ∈ 𝒢_2`. -/
theorem thetaCircle_isGn : thetaCircle.IsGn 2 := by
  intro v
  cases v
  · left
    refine ⟨?_, fun _ h => Bool.noConfusion h⟩
    show {e : Fin 2 | false = false}.ncard = 2
    simp
  · right
    refine ⟨?_, fun _ h => Bool.noConfusion h⟩
    show {e : Fin 2 | true = true}.ncard = 2
    simp

/-- Edge labels of the theta graph: `U` on edge `0`, `L` on edge `1`. -/
def thetaEdgeLab : Fin 2 → SL(2, ℚ) := ![upperUni, lowerUni]

/-- The labelling of `thetaCircle` by `SL(2, ℚ)`: edges `U`, `L`, the loop the class of `U`
(Sikora, §4, p. 11: edges labelled by elements of `G`, loops by conjugacy classes). -/
def thetaCircleLab : thetaCircle.Labelling SL(2, ℚ) :=
  ⟨thetaEdgeLab, fun _ ↦ ConjClasses.mk upperUni⟩

/-- The two edge labels of `thetaCircleLab` do not commute. -/
theorem thetaCircleLab_edge_ne_comm :
    thetaCircleLab.edge (0 : Fin 2) * thetaCircleLab.edge (1 : Fin 2) ≠
      thetaCircleLab.edge (1 : Fin 2) * thetaCircleLab.edge (0 : Fin 2) :=
  upperUni_mul_lowerUni_ne

/-- The loop label of `thetaCircleLab` is not the class of the identity. -/
theorem thetaCircleLab_loop_ne_one : thetaCircleLab.loop () ≠ ConjClasses.mk 1 := by
  intro h
  apply upperUni_ne_one
  have hc : IsConj upperUni 1 := ConjClasses.mk_eq_mk_iff_isConj.1 h
  simpa using hc

/-- The theta graph with a loop, labelled `U`, `L` and the class of `U`: an element of
`𝒢_2(SL(2, ℚ))` (Sikora, §4, p. 11). -/
def thetaCircleRep : LabelledGraphRep SL(2, ℚ) 2 := ⟨thetaCircle, thetaCircle_isGn, thetaCircleLab⟩

/-- The theta graph with both edges labelled by the rotation `[[0, 1], [-1, 0]] ∈ SL(2, ℚ)`. -/
def thetaSwapRep : LabelledGraphRep SL(2, ℚ) 2 := thetaRep swapMat

/-- `θ(thetaSwapRep) = 2` under the identity representation of `SL(2, ℚ)` (Sikora's (4.5), with
the alternating tensors at the two vertices). -/
theorem tensorEval_thetaSwapRep : thetaSwapRep.tensorEval (MonoidHom.id SL(2, ℚ)) = 2 :=
  tensorEval_theta_swap (MonoidHom.id SL(2, ℚ)) swapMat rfl

/-- Beginnings of the three edges of the zigzag `s → v ← w → t` (`s = 0`, `v = 1`, `w = 2`,
`t = 3`): edge `0` starts at `s`, edges `1` and `2` at `w`. -/
def zigzagSrc : Fin 3 → Fin 4 := ![0, 2, 2]

/-- Ends of the edges of the zigzag: edges `0` and `1` end at `v`, edge `2` at `t`. -/
def zigzagTgt : Fin 3 → Fin 4 := ![1, 1, 3]

/-- Incidence numbers of the zigzag: edge `0` is incidence `1` at both ends; edge `1` is `1` at
`w` and `2` at `v`; edge `2` is `2` at `w` and `1` at `t`. -/
def zigzagIdx : Fin 3 × Bool → ℕ := fun h ↦
  if h.1 = 0 then 1 else if h.1 = 1 then (bif h.2 then 2 else 1) else (bif h.2 then 1 else 2)

/-- The numbering axiom of the zigzag at each of its four vertices. -/
theorem zigzagBij (v : Fin 4) :
    Set.BijOn zigzagIdx {h | (bif h.2 then zigzagTgt h.1 else zigzagSrc h.1) = v}
      (Set.Icc 1
        {h : Fin 3 × Bool | (bif h.2 then zigzagTgt h.1 else zigzagSrc h.1) = v}.ncard) := by
  fin_cases v
  · exact bijOn_of_forall _ _ 1 (by rw [Set.ncard_eq_toFinset_card']; rfl)
      (by decide) (by decide) (by decide)
  · exact bijOn_of_forall _ _ 2 (by rw [Set.ncard_eq_toFinset_card']; rfl)
      (by decide) (by decide) (by decide)
  · exact bijOn_of_forall _ _ 2 (by rw [Set.ncard_eq_toFinset_card']; rfl)
      (by decide) (by decide) (by decide)
  · exact bijOn_of_forall _ _ 1 (by rw [Set.ncard_eq_toFinset_card']; rfl)
      (by decide) (by decide) (by decide)

/-- The zigzag `s → v ← w → t` with a loop: `s = 0` a 1-valent source, `t = 3` a 1-valent sink,
`v = 1` a 2-valent sink, `w = 2` a 2-valent source, three edges and one loop; in `𝒢_2'`. -/
def zigzagCircle : SikoraGraph :=
  SikoraGraph.mk (Fin 4) (Fin 3) Unit zigzagSrc zigzagTgt zigzagIdx zigzagBij

/-- `zigzagCircle ∈ 𝒢_2'` with source `0` and sink `3`. -/
theorem zigzagCircle_isGnPrime : zigzagCircle.IsGnPrime 2 (0 : Fin 4) (3 : Fin 4) where
  source := by
    show {e : Fin 3 | zigzagSrc e = 0}.ncard = 1 ∧ ∀ e : Fin 3, zigzagTgt e ≠ 0
    exact ⟨by rw [Set.ncard_eq_toFinset_card']; rfl, by decide⟩
  sink := by
    show {e : Fin 3 | zigzagTgt e = 3}.ncard = 1 ∧ ∀ e : Fin 3, zigzagSrc e ≠ 3
    exact ⟨by rw [Set.ncard_eq_toFinset_card']; rfl, by decide⟩
  source_unique := by
    show ∀ v : Fin 4,
      ({e : Fin 3 | zigzagSrc e = v}.ncard = 1 ∧ ∀ e : Fin 3, zigzagTgt e ≠ v) → v = 0
    intro v hv
    fin_cases v <;> first
      | rfl
      | exact (hv.2 0 (by decide)).elim
      | exact (hv.2 2 (by decide)).elim
      | (rw [Set.ncard_eq_toFinset_card'] at hv; exact absurd hv.1 (by decide))
  sink_unique := by
    show ∀ v : Fin 4,
      ({e : Fin 3 | zigzagTgt e = v}.ncard = 1 ∧ ∀ e : Fin 3, zigzagSrc e ≠ v) → v = 3
    intro v hv
    fin_cases v <;> first
      | rfl
      | exact (hv.2 0 (by decide)).elim
      | exact (hv.2 1 (by decide)).elim
      | (rw [Set.ncard_eq_toFinset_card'] at hv; exact absurd hv.1 (by decide))
  other := by
    show ∀ v : Fin 4, v ≠ 0 → v ≠ 3 →
      ({e : Fin 3 | zigzagSrc e = v}.ncard = 2 ∧ ∀ e : Fin 3, zigzagTgt e ≠ v) ∨
        ({e : Fin 3 | zigzagTgt e = v}.ncard = 2 ∧ ∀ e : Fin 3, zigzagSrc e ≠ v)
    intro v h0 h3
    fin_cases v <;> first
      | exact absurd rfl h0
      | exact absurd rfl h3
      | exact Or.inl ⟨by rw [Set.ncard_eq_toFinset_card']; rfl, by decide⟩
      | exact Or.inr ⟨by rw [Set.ncard_eq_toFinset_card']; rfl, by decide⟩

/-- Edge labels of the zigzag: `U` on `s → v`, `L` on `w → v`, `U` on `w → t`. -/
def zigzagEdgeLab : Fin 3 → SL(2, ℚ) := ![upperUni, lowerUni, upperUni]

/-- The zigzag with a loop, labelled by `SL(2, ℚ)`: an element of `𝒢_2'(SL(2, ℚ))` whose three
edges carry the non-commuting `U`, `L`, `U` and whose loop carries the class of `L`
(Sikora, §4, p. 13). -/
def zigzagRelRep : LabelledRelGraphRep SL(2, ℚ) 2 where
  graph := zigzagCircle
  s := (0 : Fin 4)
  t := (3 : Fin 4)
  isGnPrime := zigzagCircle_isGnPrime
  label := ⟨zigzagEdgeLab, fun _ ↦ ConjClasses.mk lowerUni⟩

/-- The labels of the two edges into the 2-valent sink `v` of `zigzagRelRep` do not commute. -/
theorem zigzagRelRep_edge_ne_comm :
    zigzagRelRep.label.edge (0 : Fin 3) * zigzagRelRep.label.edge (1 : Fin 3) ≠
      zigzagRelRep.label.edge (1 : Fin 3) * zigzagRelRep.label.edge (0 : Fin 3) :=
  upperUni_mul_lowerUni_ne

/-- Sikora's `EL_g` at `SL(2, ℚ)`: the edge labelled `U` with a loop labelled by the class of `L`
(Lemma 4.5 (3), p. 16). -/
def edgeCircleRepSL2 : LabelledRelGraphRep SL(2, ℚ) 2 :=
  edgeCircleRep 2 upperUni (ConjClasses.mk lowerUni)

/-- `[EL]` is not the unit of `ℚ𝒢_2'(SL(2, ℚ))`. -/
theorem edgeCircleRepSL2_ne_one :
    LabelledRelGraphAlgebra.of SL(2, ℚ) 2 ℚ (Quot.mk _ edgeCircleRepSL2) ≠ 1 :=
  labelledRelGraphAlgebra_edgeCircle_ne_one ℚ upperUni (ConjClasses.mk lowerUni)

/-- Sikora's `E_g` at `SL(2, ℚ)`: the single edge labelled `U` (Lemma 4.5 (2), p. 16); a helper,
not a row — one edge, no loop. -/
def intervalRepSL2 : LabelledRelGraphRep SL(2, ℚ) 2 := LabelledRelGraphRep.interval 2 upperUni

/-- `Θ(E_U) = U` under the identity representation (Lemma 4.5 (2)). -/
theorem tensorEval_intervalRepSL2 :
    LabelledGnPrime.tensorEval (MonoidHom.id SL(2, ℚ)) (Quot.mk _ intervalRepSL2) =
      (upperUni : Matrix (Fin 2) (Fin 2) ℚ) :=
  LabelledGnPrime.tensorEval_interval (MonoidHom.id SL(2, ℚ)) upperUni

/-- Arcs of the edges of the labelled theta graph: edge `0` (label `U`) cut into the arcs `L⁻¹`
then `U L` (later arcs on the left: `U L · L⁻¹ = U`); edge `1` (label `L`) a single arc. -/
def thetaArcsEdge : Fin 2 → List SL(2, ℚ) := ![[lowerUni⁻¹, upperUni * lowerUni], [lowerUni]]

/-- Arcs of the loop: `L` then `U L⁻¹`; the product `U L⁻¹ · L = U` lies in the loop's class. -/
def thetaArcsLoop : List SL(2, ℚ) := [lowerUni, upperUni * lowerUni⁻¹]

/-- No edge is cut into zero arcs. -/
theorem thetaArcsEdge_ne_nil : ∀ e : Fin 2, thetaArcsEdge e ≠ [] := by
  intro e
  fin_cases e <;> exact List.cons_ne_nil _ _

/-- The arc labels of each edge multiply, later arcs on the left, to the edge label. -/
theorem thetaArcsEdge_prod : ∀ e : Fin 2, (thetaArcsEdge e).reverse.prod = thetaEdgeLab e := by
  intro e
  fin_cases e <;> simp [thetaArcsEdge, thetaEdgeLab, mul_assoc]

/-- The arc labels of the loop multiply into the loop's class. -/
theorem thetaArcsLoop_prod :
    ConjClasses.mk thetaArcsLoop.reverse.prod = ConjClasses.mk upperUni := by
  have h : thetaArcsLoop.reverse.prod = upperUni := by simp [thetaArcsLoop, mul_assoc]
  rw [h]

/-- The decomposition of the labelled theta graph into arcs, sources and sinks: edge `0` in two
arcs, edge `1` in one, the loop in two (Sikora, §4, pp. 13–14). -/
def thetaCircleArcs : thetaCircleLab.ArcDecomposition where
  edgeArcs := thetaArcsEdge
  loopArcs := fun _ ↦ thetaArcsLoop
  edgeArcs_ne_nil := thetaArcsEdge_ne_nil
  loopArcs_ne_nil := fun _ ↦ List.cons_ne_nil _ _
  edge_prod := thetaArcsEdge_prod
  loop_prod := fun _ ↦ thetaArcsLoop_prod

/-- Edge `0` of `thetaCircleArcs` is cut into two arcs: the decomposition is not the trivial one. -/
theorem thetaCircleArcs_length_zero : (thetaCircleArcs.edgeArcs (0 : Fin 2)).length = 2 := rfl

/-- `zigzagRelRep` written out as a reducible term, so that its source `0`, its sink `3` and its
vertex type `Fin 4` are visible to `simp`. -/
abbrev zigzagRelRepR : LabelledRelGraphRep SL(2, ℚ) 2 :=
  ⟨SikoraGraph.mk (Fin 4) (Fin 3) Unit zigzagSrc zigzagTgt zigzagIdx zigzagBij, (0 : Fin 4),
    (3 : Fin 4), zigzagCircle_isGnPrime, ⟨zigzagEdgeLab, fun _ ↦ ConjClasses.mk lowerUni⟩⟩

/-- `zigzagRelRepR` is the zigzag element `zigzagRelRep` of `𝒢_2'(SL(2, ℚ))`. -/
theorem zigzagRelRepR_eq : zigzagRelRepR = zigzagRelRep := rfl

/-- The 2-valent sink `v = 1` of the zigzag `s → v ← w → t`, neither the source nor the sink, sits
at height `1/2` of `X × I`, strictly between the bottom (`s`, height `0`) and the top (`t`,
height `1`). Catches a height placing the inner vertices on the boundary `X × {0}` or `X × {1}`;
the single edge `E_g` has no inner vertex and cannot see this.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
theorem height_zigzagRelRepR :
    (LabelledRelGraphRep.height zigzagRelRepR (1 : Fin 4) : ℝ) = 1 / 2 := by
  simp [LabelledRelGraphRep.height]

end Skein

end

attribute [local simp] Skein.LabelledRelGraphRep.height
