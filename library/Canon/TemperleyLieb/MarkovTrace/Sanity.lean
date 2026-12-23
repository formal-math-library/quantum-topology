import Canon.TemperleyLieb.MarkovTrace
import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Interchange
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Lemmas.TemperleyLieb.MarkovProperty
import Canon.Lemmas.TemperleyLieb.Generator
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.Pivotal
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.NegligibleQuotient

/-!
# Tests for the Markov trace and for negligible morphisms

Values of the closure on explicit diagrams; the colour formula for the number of loops of a closure
and its consequences (the trace of the identity, the trace property, the Markov trace at an integer
loop value as a number of colourings); the traces of the generators and of the Jones–Wenzl element
on two strands; the Markov property for an added strand joined by the last generator, the trace of
the product of all the generators, and the uniqueness of the family of linear forms with the four
properties of the Markov trace (value `1` on the empty diagram, trace property, factor `δ` for an
added strand, Markov property); negligible morphisms at the loop values `0` and `1`, and morphisms
that are not negligible; the Markov trace as the trace of the pivotal structure of the
Temperley–Lieb category, and the negligible morphisms as the members of the negligible tensor ideal
of that pivotal category.
-/

namespace TemperleyLiebB.TraceSanity

open CategoryTheory Sum

universe u

/-! ### The number of loops of a closure -/

/-- The closure of the identity on three strands has three loops. -/
theorem closureLoops_idPartner_three : closureLoops (idPartner 3) = 3 := by decide

/-- The closure of the identity on no strand has no loop. -/
theorem closureLoops_idPartner_zero : closureLoops (idPartner 0) = 0 := by decide

/-- The closure of the generator on two strands, a cap above a cup, is one loop. -/
theorem closureLoops_cupCap_two :
    closureLoops (cupCapPartner (n := 2) 0 (by decide)) = 1 := by decide

/-- The closure of the first generator on three strands has two loops. -/
theorem closureLoops_cupCap_three :
    closureLoops (cupCapPartner (n := 3) 0 (by decide)) = 2 := by decide

/-- The closure of the product of the two generators on three strands is a single loop. -/
theorem closureLoops_stack_cupCap :
    closureLoops (stack (cupCapPartner (n := 3) 0 (by decide))
      (cupCapPartner (n := 3) 1 (by decide))).1 = 1 := by decide

/-- Colour formula: for a pairing of `n` bottom and `n` top points without fixed points, the
number of colourings of the `n` closing arcs with colours in `C` that are constant on the arcs
of the pairing is `(number of colours) ^ (number of loops of the closure)`. Each loop of the
closure is coloured freely, so this characterises the number of loops. -/
theorem closureLoops_colour_formula {C : Type*} [Fintype C] [Nonempty C] {n : ℕ}
    {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (hf : IsPairing f ∅) :
    ∑ c : Fin n → C, colMatrix C f c c = Fintype.card C ^ closureLoops f :=
  sum_colMatrix_diag hf

/-- The closure of the identity on `n` strands has `n` loops, for every `n`. -/
theorem closureLoops_idPartner (n : ℕ) : closureLoops (idPartner n) = n := by
  have e := closureLoops_colour_formula (C := Bool) (isPairing_idPartner n)
  have h1 : ∑ c : Fin n → Bool, colMatrix Bool (idPartner n) c c = 2 ^ n := by
    rw [colMatrix_idPartner]
    simp
  rw [h1, Fintype.card_bool] at e
  exact (Nat.pow_right_injective (le_refl 2) e).symm

/-- Closing up a stack of two strips does not depend on which of the two is on top: the loops
closed in the middle together with the loops of the closure are as many either way. -/
theorem closureLoops_stack_comm {m n : ℕ} {a : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {b : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    (stack a b).2 + closureLoops (stack a b).1 = (stack b a).2 + closureLoops (stack b a).1 := by
  have e1 : (colMatrix Bool a * colMatrix Bool b).trace =
      2 ^ ((stack a b).2 + closureLoops (stack a b).1) := by
    rw [colMatrix_mul ha hb, Matrix.trace_smul, Matrix.trace,
      show (∑ i, (colMatrix Bool (stack a b).1).diag i) =
        ∑ c, colMatrix Bool (stack a b).1 c c from rfl,
      closureLoops_colour_formula (isPairing_stack ha hb), Fintype.card_bool, smul_eq_mul, pow_add]
  have e2 : (colMatrix Bool b * colMatrix Bool a).trace =
      2 ^ ((stack b a).2 + closureLoops (stack b a).1) := by
    rw [colMatrix_mul hb ha, Matrix.trace_smul, Matrix.trace,
      show (∑ i, (colMatrix Bool (stack b a).1).diag i) =
        ∑ c, colMatrix Bool (stack b a).1 c c from rfl,
      closureLoops_colour_formula (isPairing_stack hb ha), Fintype.card_bool, smul_eq_mul, pow_add]
  rw [Matrix.trace_mul_comm, e2] at e1
  exact (Nat.pow_right_injective (le_refl 2) e1).symm

/-- The closure of two pairings placed side by side has the loops of both closures. -/
theorem closureLoops_tensorPartner {m n : ℕ} {a : Fin m ⊕ Fin m → Fin m ⊕ Fin m}
    {b : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    closureLoops (tensorPartner a b) = closureLoops a + closureLoops b := by
  have e := closureLoops_colour_formula (C := Bool) (isPairing_tensorPartner ha hb)
  simp only [colMatrix_tensorPartner] at e
  rw [sum_fin_add_pi (fun Y₁ Y₂ => colMatrix Bool a Y₁ Y₁ * colMatrix Bool b Y₂ Y₂)] at e
  simp only [← Finset.mul_sum] at e
  rw [← Finset.sum_mul, closureLoops_colour_formula ha, closureLoops_colour_formula hb,
    ← pow_add, Fintype.card_bool] at e
  exact (Nat.pow_right_injective (le_refl 2) e).symm

/-! ### Values and properties of the Markov trace -/

section Trace

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The Markov trace of a basis diagram is `δ` to the number of loops of its closure. -/
theorem markovTrace_basis (a : Diagram n n) :
    markovTrace k δ n (TL.basis k δ n a) = δ ^ a.closureLoops := by
  have key : (Finsupp.lift k k (Diagram n n) fun a => δ ^ a.closureLoops) (Finsupp.single a 1) =
      δ ^ a.closureLoops := by
    simp
  rw [TL.basis_apply]
  exact key

/-- Colour formula for the Markov trace: at the loop value `N`, the number of elements of a
finite set of colours `C`, the Markov trace of a diagram on `n` strands is the number of ways to
colour the `n` closing strands with colours in `C` so that the two ends of every arc of the
diagram have the same colour; the bottom point `i` and the top point `i` carry the colour of the
`i`-th closing strand. Each loop of the closure is coloured freely, so this fixes the number of
loops of the closure. -/
theorem markovTrace_basis_eq_card_colourings {C : Type*} [Fintype C] [Nonempty C]
    (a : Diagram n n) :
    markovTrace ℤ (Fintype.card C : ℤ) n (TL.basis ℤ (Fintype.card C : ℤ) n a) =
      Nat.card {c : Fin n → C // ∀ w, Sum.elim c c (a.1 w) = Sum.elim c c w} := by
  classical
  have e := closureLoops_colour_formula (C := C) a.isPairing
  have h : ∑ c : Fin n → C, colMatrix C a.1 c c =
      Nat.card {c : Fin n → C // ∀ w, Sum.elim c c (a.1 w) = Sum.elim c c w} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold colMatrix wt Compat
    congr
  rw [markovTrace_basis, ← Nat.cast_pow]
  exact congrArg Nat.cast (e.symm.trans h)

/-- The Markov trace of the unit of the algebra on `n` strands is `δ ^ n`. -/
theorem markovTrace_one : markovTrace k δ n 1 = δ ^ n := by
  rw [← TL.basis_id, markovTrace_basis]
  exact congrArg (δ ^ ·) (closureLoops_idPartner n)

/-- Divided by `δ ^ n`, the Markov trace takes the value `1` on the unit: this is the
normalisation of Aharonov, Jones and Landau. -/
theorem markovTrace_one_normalised (hδ : IsUnit δ) :
    Ring.inverse (δ ^ n) * markovTrace k δ n 1 = 1 := by
  rw [markovTrace_one]
  exact Ring.inverse_mul_cancel _ (hδ.pow n)

/-- The Markov trace of the generator on two strands is `δ`: its closure is one loop. -/
theorem markovTrace_gen_two : markovTrace k δ 2 (TL.gen k δ 0 (by decide)) = δ := by
  rw [TL.gen_eq, markovTrace_basis]
  have h : (Diagram.cupCap (n := 2) 0 (by decide)).closureLoops = 1 := by decide
  rw [h, pow_one]

/-- The Markov trace of the first generator on three strands is `δ ^ 2`. -/
theorem markovTrace_gen_three : markovTrace k δ 3 (TL.gen k δ 0 (by decide)) = δ ^ 2 := by
  rw [TL.gen_eq, markovTrace_basis]
  have h : (Diagram.cupCap (n := 3) 0 (by decide)).closureLoops = 2 := by decide
  rw [h]

/-- The Markov trace of a composite of two combinations of diagrams, one from `m` to `n` points
and one back, does not depend on the order in which they are composed. -/
theorem markovTrace_compose_comm {m : ℕ} (x : Diagram m n →₀ k) (y : Diagram n m →₀ k) :
    markovTrace k δ m (compose δ x y) = markovTrace k δ n (compose δ y x) := by
  have key : ∀ (x : Diagram m n →₀ k) (y : Diagram n m →₀ k),
      (Finsupp.lift k k (Diagram m m) fun a => δ ^ a.closureLoops) (compose δ x y) =
        (Finsupp.lift k k (Diagram n n) fun a => δ ^ a.closureLoops) (compose δ y x) := by
    intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
      | single b s =>
        have e := closureLoops_stack_comm a.isPairing b.isPairing
        have e' : a.loops b + (a.comp b).closureLoops = b.loops a + (b.comp a).closureLoops := e
        rw [compose_single_single, compose_single_single]
        simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_mul, smul_eq_mul]
        calc r * s * δ ^ a.loops b * δ ^ (a.comp b).closureLoops
            = r * s * δ ^ (a.loops b + (a.comp b).closureLoops) := by rw [pow_add]; ring
          _ = s * r * δ ^ (b.loops a + (b.comp a).closureLoops) := by rw [e', mul_comm r s]
          _ = s * r * δ ^ b.loops a * δ ^ (b.comp a).closureLoops := by rw [pow_add]; ring
  exact key x y

/-- The Markov trace is a trace: its values on `x * y` and on `y * x` agree. -/
theorem markovTrace_mul_comm (x y : TL k δ n) :
    markovTrace k δ n (x * y) = markovTrace k δ n (y * x) := by
  rw [TL.mul_def, TL.mul_def]
  exact markovTrace_compose_comm y x

/-- Adding a vertical strand multiplies the Markov trace by `δ`: the new strand closes up to
one more loop. -/
theorem markovTrace_addStrand (x : TL k δ n) :
    markovTrace k δ (n + 1) (TL.addStrand k δ n x) = δ * markovTrace k δ n x := by
  induction x using TL.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
  | smul r x h => rw [map_smul, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | basis a =>
    have e : (a.tensor (Diagram.id 1)).closureLoops = a.closureLoops + 1 := by
      have e1 := closureLoops_tensorPartner a.isPairing (isPairing_idPartner 1)
      rw [closureLoops_idPartner 1] at e1
      exact e1
    rw [TL.addStrand_basis, markovTrace_basis, markovTrace_basis, e, pow_succ, mul_comm]

/-- The Markov trace of the product of the two generators on three strands is `δ`, the trace of
the generator on two strands: an instance of the Markov property. -/
theorem markovTrace_gen_mul_gen :
    markovTrace k δ 3 (TL.gen k δ 0 (by decide) * TL.gen k δ 1 (by decide)) = δ := by
  rw [TL.gen_eq, TL.gen_eq, TL.basis_mul_basis, map_smul, markovTrace_basis]
  have h1 : (Diagram.cupCap (n := 3) 1 (by decide)).loops (Diagram.cupCap 0 (by decide)) = 0 := by
    decide
  have h2 : ((Diagram.cupCap (n := 3) 1 (by decide)).comp
      (Diagram.cupCap 0 (by decide))).closureLoops = 1 := by decide
  rw [h1, h2, pow_zero, one_smul, pow_one]

/-- The Markov property: an element `x` of the algebra on `n + 1` strands, with one more strand
added on the right and then multiplied by the last generator on `n + 2` strands, has the trace
of `x`; the generator joins the added strand to the closure of the last strand of `x`. -/
theorem markovTrace_addStrand_mul_gen (x : TL k δ (n + 1)) :
    markovTrace k δ (n + 2) (TL.addStrand k δ (n + 1) x * TL.gen k δ n (Nat.lt_succ_self _)) =
      markovTrace k δ (n + 1) x := by
  have key : ∀ y : Diagram (n + 1) (n + 1) →₀ k,
      ptrace δ (n + 1) (compose δ (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)
        (tensorLin y (Finsupp.single (Diagram.id 1) 1))) = y := by
    intro y
    have h := ptrace_compose δ (Finsupp.single (Diagram.id (n + 1)) 1) y
      (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)
    rw [ptrace_single_cupCap, compose_id_left, compose_id_left, tensorLin_single_single,
      Diagram.tensor_id, mul_one, compose_id_left] at h
    exact h
  exact (markovTrace_ptrace δ _).symm.trans (congrArg (markovTrace k δ (n + 1)) (key x))

/-- The Markov property with the generator on the other side. -/
theorem markovTrace_gen_mul_addStrand (x : TL k δ (n + 1)) :
    markovTrace k δ (n + 2) (TL.gen k δ n (Nat.lt_succ_self _) * TL.addStrand k δ (n + 1) x) =
      markovTrace k δ (n + 1) x := by
  rw [markovTrace_mul_comm, markovTrace_addStrand_mul_gen]

/-- The Markov trace of the product `e₀ e₁ ⋯ eₙ` of all the generators on `n + 2` strands is
`δ`: by the Markov property the generators are removed one by one. -/
theorem markovTrace_prod_gen (n : ℕ) :
    markovTrace k δ (n + 2)
        ((List.ofFn fun i : Fin (n + 1) =>
          TL.gen k δ (i : ℕ) (Nat.succ_lt_succ i.isLt : (i : ℕ) + 1 < n + 2)).prod) = δ := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    exact markovTrace_gen_two
  | succ n ih =>
    have e : (List.ofFn fun i : Fin (n + 2) =>
        TL.gen k δ (i : ℕ) (Nat.succ_lt_succ i.isLt : (i : ℕ) + 1 < n + 3)).prod =
        TL.addStrand k δ (n + 2) ((List.ofFn fun i : Fin (n + 1) =>
          TL.gen k δ (i : ℕ) (Nat.succ_lt_succ i.isLt : (i : ℕ) + 1 < n + 2)).prod) *
          TL.gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        ← TL.addStrandHom_apply, map_list_prod, List.map_ofFn]
      congr 3
      funext i
      exact (TL.addStrand_gen (i : ℕ) _).symm
    rw [e, markovTrace_addStrand_mul_gen, ih]

/-- Uniqueness of the Markov trace: a family of linear forms on the Temperley–Lieb algebras
that takes the value `1` on the empty diagram, is a trace, is multiplied by `δ` when a strand
is added and has the Markov property is the Markov trace. -/
theorem eq_markovTrace_of_markov (τ : ∀ n : ℕ, TL k δ n →ₗ[k] k) (h0 : τ 0 1 = 1)
    (hcomm : ∀ (n : ℕ) (x y : TL k δ n), τ n (x * y) = τ n (y * x))
    (hadd : ∀ (n : ℕ) (x : TL k δ n), τ (n + 1) (TL.addStrand k δ n x) = δ * τ n x)
    (hmarkov : ∀ (n : ℕ) (x : TL k δ (n + 1)),
      τ (n + 2) (TL.addStrand k δ (n + 1) x * TL.gen k δ n (Nat.lt_succ_self (n + 1))) =
        τ (n + 1) x) (n : ℕ) :
    τ n = markovTrace k δ n :=
  TemperleyLiebB.eq_markovTrace_of_markov τ h0 hcomm hadd hmarkov n

/-- The Markov trace of the Jones–Wenzl element on two strands is `δ ^ 2 - 1`, the third
quantum integer, when `δ` is invertible. -/
theorem markovTrace_jonesWenzl_two (hδ : IsUnit δ) :
    markovTrace k δ 2 (jonesWenzl k δ 2) = δ ^ 2 - 1 := by
  have hJ : jonesWenzl k δ 2 = 1 - Ring.inverse δ • TL.gen k δ 0 (by decide) := by
    simp only [jonesWenzl, TL.addStrand_one, one_mul, mul_one]
    simp
  rw [hJ, map_sub, map_smul, markovTrace_one, markovTrace_gen_two, smul_eq_mul,
    Ring.inverse_mul_cancel _ hδ]

end Trace

/-! ### Negligible morphisms -/

section Negligible

variable {k : Type u} [CommRing k] {δ : k}

/-- The zero morphism from `m` to `n` is negligible. -/
theorem isNegligible_zero (m n : ℕ) :
    IsNegligible k δ (0 : TLCat.obj k δ m ⟶ TLCat.obj k δ n) := by
  intro y
  show markovTrace k δ n (y ≫ (0 : TLCat.obj k δ m ⟶ TLCat.obj k δ n)) = 0
  rw [Limits.comp_zero]
  exact map_zero _

/-- The sum of two negligible morphisms is negligible. -/
theorem isNegligible_add {m n : ℕ} {x x' : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : IsNegligible k δ x) (hx' : IsNegligible k δ x') : IsNegligible k δ (x + x') := by
  intro y
  show markovTrace k δ n (y ≫ (x + x')) = 0
  rw [Preadditive.comp_add]
  have h1 : markovTrace k δ n (y ≫ x) = 0 := hx y
  have h2 : markovTrace k δ n (y ≫ x') = 0 := hx' y
  exact (map_add (markovTrace k δ n) _ _).trans (by rw [h1, h2, add_zero])

/-- A negligible morphism preceded by any morphism is negligible. -/
theorem isNegligible_comp {l m n : ℕ} (u : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n} (hx : IsNegligible k δ x) :
    IsNegligible k δ (u ≫ x) := by
  intro y
  show markovTrace k δ n (y ≫ u ≫ x) = 0
  rw [← Category.assoc]
  exact hx (y ≫ u)

/-- Negligibility can be tested on the composites in the other order, which are endomorphisms
of the source: a morphism `x` from `m` to `n` is negligible exactly when the Markov trace of
`x ≫ y` vanishes for every `y` from `n` to `m`. -/
theorem isNegligible_iff_comp_swap {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    IsNegligible k δ x ↔
      ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ m (x ≫ y) = 0 := by
  have h : ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m,
      markovTrace k δ n (y ≫ x) = markovTrace k δ m (x ≫ y) :=
    fun y => markovTrace_compose_comm (δ := δ) (m := n) (n := m) y x
  exact ⟨fun hx y => (h y).symm.trans (hx y), fun hx y => (h y).trans (hx y)⟩

/-- A negligible morphism followed by any morphism is negligible. -/
theorem isNegligible_comp_right {l m n : ℕ} {x : TLCat.obj k δ l ⟶ TLCat.obj k δ m}
    (hx : IsNegligible k δ x) (w : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    IsNegligible k δ (x ≫ w) := by
  rw [isNegligible_iff_comp_swap] at hx ⊢
  intro y
  rw [Category.assoc]
  exact hx (w ≫ y)

/-- A negligible endomorphism has Markov trace zero. -/
theorem markovTrace_eq_zero_of_isNegligible {n : ℕ}
    (x : TLCat.obj k δ n ⟶ TLCat.obj k δ n) (hx : IsNegligible k δ x) :
    markovTrace k δ n x = 0 := by
  have h : markovTrace k δ n (𝟙 (TLCat.obj k δ n) ≫ x) = 0 := hx (𝟙 _)
  rwa [Category.id_comp] at h

/-- The identity of the object `0`, the empty diagram, is not negligible: its trace is `1`. -/
theorem not_isNegligible_id_zero [Nontrivial k] :
    ¬ IsNegligible k δ (𝟙 (TLCat.obj k δ 0)) := by
  intro h
  have h1 := markovTrace_eq_zero_of_isNegligible _ h
  have h2 : markovTrace k δ 0 (𝟙 (TLCat.obj k δ 0)) = δ ^ 0 := markovTrace_one
  rw [h2, pow_zero] at h1
  exact one_ne_zero h1

/-- The identity of the object `1`, a single strand, is negligible exactly when the loop value
is zero: the composites of the identity with the endomorphisms `c • 𝟙` of `1` have the traces
`c * δ`. -/
theorem isNegligible_id_one_iff :
    IsNegligible k δ (𝟙 (TLCat.obj k δ 1)) ↔ δ = 0 := by
  have h1 : markovTrace k δ 1 (𝟙 (TLCat.obj k δ 1)) = δ ^ 1 := markovTrace_one
  constructor
  · intro h
    have h2 := markovTrace_eq_zero_of_isNegligible _ h
    rwa [h1, pow_one] at h2
  · intro hδ y
    have hy : ∀ y : TL k δ 1, markovTrace k δ 1 y = 0 := by
      intro y
      induction y using TL.induction_on with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul r y h => rw [map_smul, h, smul_zero]
      | basis a =>
        have hall : ∀ a : Diagram 1 1, a.closureLoops = 1 := by decide
        rw [markovTrace_basis, hall a, pow_one, hδ]
    show markovTrace k δ 1 (y ≫ 𝟙 (TLCat.obj k δ 1)) = 0
    rw [Category.comp_id]
    exact hy y

/-- At the loop value `1`, the element `1 - e` of the Temperley–Lieb algebra on two strands,
with `e` the generator, is negligible: it is the Jones–Wenzl element on two strands, whose
trace `δ ^ 2 - 1` vanishes. -/
theorem isNegligible_one_sub_gen :
    IsNegligible k (1 : k)
      ((1 - TL.gen k 1 0 (by decide) : TL k (1 : k) 2) :
        TLCat.obj k (1 : k) 2 ⟶ TLCat.obj k (1 : k) 2) := by
  have hy : ∀ y : TL k (1 : k) 2,
      markovTrace k (1 : k) 2 ((1 - TL.gen k 1 0 (by decide)) * y) = 0 := by
    intro y
    induction y using TL.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_zero]
    | smul r y h => rw [mul_smul_comm, map_smul, h, smul_zero]
    | basis a =>
      have hall : ∀ a : Diagram 2 2, a = Diagram.id 2 ∨ a = Diagram.cupCap 0 (by decide) := by
        decide
      rcases hall a with rfl | rfl
      · rw [TL.basis_id, mul_one, map_sub, markovTrace_one, markovTrace_gen_two]
        simp
      · rw [← TL.gen_eq, sub_mul, one_mul, TL.gen_mul_self, one_smul, sub_self, map_zero]
  exact fun y => hy y

/-- At the loop value `1` the identity of the object `2` is not negligible: its trace is `1`. -/
theorem not_isNegligible_id_two [Nontrivial k] :
    ¬ IsNegligible k (1 : k) (𝟙 (TLCat.obj k (1 : k) 2)) := by
  intro h
  have h1 := markovTrace_eq_zero_of_isNegligible _ h
  have h2 : markovTrace k (1 : k) 2 (𝟙 (TLCat.obj k (1 : k) 2)) = (1 : k) ^ 2 := markovTrace_one
  rw [h2, one_pow] at h1
  exact one_ne_zero h1

end Negligible

/-! ### The Markov trace as the trace of a pivotal category -/

open MonoidalCategory

section Pivotal

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The Temperley–Lieb category is pivotal, every object being its own dual through the nested
cups and caps. The left trace of a diagram, an endomorphism of the unit object `0`, is `δ` to
the number of loops of the closure of the diagram, times the empty diagram. -/
theorem leftTrace_single (a : Diagram n n) :
    PivotalCategoryB.leftTrace (X := TLCat.obj k δ n) (Finsupp.single a (1 : k)) =
      δ ^ a.closureLoops • 𝟙 (𝟙_ (TLCat k δ)) := by
  obtain ⟨e, he, hc⟩ := TLCat.exists_leftTrace_single (δ := δ) a
  have h := closureLoops_colour_formula (C := Bool) a.isPairing
  rw [Fintype.card_bool, ← hc] at h
  rw [he, Nat.pow_right_injective (le_refl 2) h]
  rfl

/-- The Markov trace is the trace of the pivotal structure of the Temperley–Lieb category: the
left trace of an element of the Temperley–Lieb algebra on `n` strands, an endomorphism of the
unit object `0`, is its Markov trace times the empty diagram. -/
theorem leftTrace_eq_markovTrace_smul (x : TL k δ n) :
    PivotalCategoryB.leftTrace (X := TLCat.obj k δ n) x =
      markovTrace k δ n x • 𝟙 (𝟙_ (TLCat k δ)) := by
  induction x using TL.induction_on with
  | zero => exact (PivotalCategoryB.leftTrace_zero _).trans (by rw [map_zero, zero_smul])
  | add x₁ x₂ h₁ h₂ =>
    exact (PivotalCategoryB.leftTrace_add _ _).trans (by rw [h₁, h₂, map_add, add_smul])
  | smul r x h =>
    exact (PivotalCategoryB.leftTrace_smul r _).trans (by rw [h, map_smul, smul_eq_mul, mul_smul])
  | basis a =>
    rw [markovTrace_basis]
    exact leftTrace_single a

/-- The pivotal structure is spherical, so the right trace is the Markov trace as well. -/
theorem rightTrace_eq_markovTrace_smul (x : TL k δ n) :
    PivotalCategoryB.rightTrace (X := TLCat.obj k δ n) x =
      markovTrace k δ n x • 𝟙 (𝟙_ (TLCat k δ)) :=
  (IsSpherical.leftTrace_eq_rightTrace (X := TLCat.obj k δ n) x).symm.trans
    (leftTrace_eq_markovTrace_smul x)

/-- The dimension of the object `n` of the Temperley–Lieb category is `δ ^ n`: the closure of
`n` strands is `n` loops. -/
theorem dim_obj (n : ℕ) :
    PivotalCategoryB.dim (TLCat.obj k δ n) = δ ^ n • 𝟙 (𝟙_ (TLCat k δ)) := by
  have h := leftTrace_eq_markovTrace_smul (k := k) (δ := δ) (n := n) 1
  rw [markovTrace_one] at h
  exact h

end Pivotal

section NegligibleIdeal

variable {K : Type u} [Field K] {δ : K}

/-- Over a field, the negligible morphisms of the Temperley–Lieb category are the morphisms of
the negligible tensor ideal of this pivotal category, the ideal of the morphisms whose trace
pairing with every morphism in the opposite direction vanishes. -/
theorem isNegligible_iff_mem_negligible {m n : ℕ} (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) :
    IsNegligible K δ x ↔
      x ∈ (CategoryTheory.TensorIdeal.negligible K (TLCat K δ)).hom (TLCat.obj K δ m)
        (TLCat.obj K δ n) := by
  rw [CategoryTheory.TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine forall_congr' fun y => ?_
  have h1 : PivotalCategoryB.leftTrace (x ≫ y) =
      markovTrace K δ n (y ≫ x) • 𝟙 (𝟙_ (TLCat K δ)) :=
    (PivotalCategoryB.leftTrace_comp_comm x y).trans (leftTrace_eq_markovTrace_smul (y ≫ x))
  have h2 : (𝟙 (𝟙_ (TLCat K δ)) : 𝟙_ (TLCat K δ) ⟶ 𝟙_ (TLCat K δ)) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  rw [h1]
  exact (smul_eq_zero_iff_left h2).symm

end NegligibleIdeal

end TemperleyLiebB.TraceSanity
