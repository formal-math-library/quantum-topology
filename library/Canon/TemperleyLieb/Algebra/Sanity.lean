import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.Links.TemperleyLieb.FlatTangles
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.Generator
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for the diagram basis, the coefficient of the identity, the generators, the added strand

Examples: the generator on two strands and the two generators on three strands, written out as
pairings; the generators as the tangles `E i` of planar algebras; the five diagrams on three
strands. Values: the rank of the algebra and the number of vectors of the diagram basis are a
Catalan number; the coefficient of the identity in `3 + 5 u` is `3`, and it is `1` on the idempotent
`1 - δ⁻¹ u` on two strands, which absorbs every element through it. Properties: the relations
`uᵢ² = δ uᵢ`, `uᵢ uⱼ uᵢ = uᵢ` for neighbours and `uᵢ uⱼ = uⱼ uᵢ` otherwise; the coefficient of the
identity is multiplicative and vanishes on the generators; adding a strand is a unital
multiplicative map that keeps the index of a generator and the coefficient of the identity; the
generators generate the algebra, each basis vector being a product of generators, and their
relations are complete: the algebra is the one presented by them. Two values of this universal
property: `uᵢ ↦ -uᵢ` is an isomorphism between the algebras with the parameters `δ` and `-δ`, and
`uᵢ ↦ u_{n-i}` is an involutive automorphism. The generators are fixed by turning the diagrams
upside down and are multiples of projections. The coefficient of the identity vanishes exactly on
the diagrams with an arc on one side, and the Jones–Wenzl idempotent on any number of strands
absorbs every element through it. The sources' cases: the Laurent polynomials in `q` with the loop
value `-q² - q⁻²` of Costantino and Lê, with the loop value `-q - q⁻¹` of Kuperberg, and the complex
numbers with any loop value.
-/

namespace TemperleyLiebB.AlgebraSanity

open Sum

universe u

/-! ### Diagrams used in the tests -/

/-- The diagram on two strands with an arc joining the two bottom points and an arc joining the
two top points. -/
def e : Diagram 2 2 :=
  ⟨Sum.elim (fun x => inl x.rev) (fun x => inr x.rev), by decide⟩

/-- The diagram on three strands with an arc joining the first two bottom points, an arc joining
the first two top points, and the third strand vertical. -/
def u₁ : Diagram 3 3 :=
  ⟨Sum.elim ![inl 1, inl 0, inr 2] ![inr 1, inr 0, inl 2], by decide⟩

/-- The diagram on three strands with an arc joining the last two bottom points, an arc joining
the last two top points, and the first strand vertical. -/
def u₂ : Diagram 3 3 :=
  ⟨Sum.elim ![inr 0, inl 2, inl 1] ![inl 0, inr 2, inr 1], by decide⟩

/-- The diagram on three strands with an arc joining the last two bottom points, an arc joining
the first two top points, and a strand from the first bottom point to the last top point. -/
def u₁₂ : Diagram 3 3 :=
  ⟨Sum.elim ![inr 2, inl 2, inl 1] ![inr 1, inr 0, inl 0], by decide⟩

/-- The diagram on three strands with an arc joining the first two bottom points, an arc joining
the last two top points, and a strand from the last bottom point to the first top point. -/
def u₂₁ : Diagram 3 3 :=
  ⟨Sum.elim ![inl 1, inl 0, inr 0] ![inl 2, inr 2, inr 1], by decide⟩

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-! ### The diagram basis -/

/-- The product of the algebra is composition, with the left factor on top. -/
theorem mul_def (x y : TL k δ n) : x * y = compose δ y x :=
  rfl

/-- The basis vector of a diagram has coefficient one on it and zero elsewhere. -/
theorem basis_apply (D : Diagram n n) : TL.basis k δ n D = Finsupp.single D 1 :=
  congrFun Finsupp.coe_basisSingleOne D

/-- The basis vector of the identity diagram is the unit of the algebra. -/
theorem basis_id : TL.basis k δ n (Diagram.id n) = 1 :=
  basis_apply _

/-- The product of two basis vectors is the basis vector of the stacked diagram, the left factor
on top, times one factor `δ` for each closed loop. -/
theorem basis_mul_basis (a b : Diagram n n) :
    TL.basis k δ n a * TL.basis k δ n b = δ ^ b.loops a • TL.basis k δ n (b.comp a) := by
  rw [basis_apply, basis_apply, basis_apply]
  show compose δ (Finsupp.single b (1 : k)) (Finsupp.single a 1) =
    δ ^ b.loops a • (Finsupp.single (b.comp a) (1 : k) : Diagram n n →₀ k)
  rw [compose_single_single]
  simp

/-- The rank of the Temperley–Lieb algebra on `n` strands is the `n`-th Catalan number. -/
theorem finrank_eq_catalan [Nontrivial k] : Module.finrank k (TL k δ n) = catalan n := by
  rw [Module.finrank_eq_card_basis (TL.basis k δ n), card_diagram_self]

/-- The Temperley–Lieb algebra on three strands has rank five. -/
theorem finrank_three : Module.finrank ℚ (TL ℚ 0 3) = 5 := by
  rw [finrank_eq_catalan, catalan_three]

/-- The dimension count through the diagram basis: over a nontrivial ring its vectors are
distinct, and there are as many of them as the `n`-th Catalan number. -/
theorem ncard_range_basis [Nontrivial k] : (Set.range (TL.basis k δ n)).ncard = catalan n := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (TL.basis k δ n).injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_diagram_self]

/-- On three strands the diagram basis has five vectors. -/
theorem ncard_range_basis_three : (Set.range (TL.basis ℚ 0 3)).ncard = 5 := by
  rw [ncard_range_basis, catalan_three]

/-- On three strands, `u₁ u₂` is the basis vector of the diagram with the top arc of `u₁` and
the bottom arc of `u₂`, and `u₂ u₁` is that of its mirror image: the left factor is on top. -/
theorem basis_u₁_mul_basis_u₂ :
    TL.basis ℚ 2 3 u₁ * TL.basis ℚ 2 3 u₂ = TL.basis ℚ 2 3 u₁₂ ∧
      TL.basis ℚ 2 3 u₂ * TL.basis ℚ 2 3 u₁ = TL.basis ℚ 2 3 u₂₁ := by
  have h1 : u₂.comp u₁ = u₁₂ := by decide
  have h2 : u₂.loops u₁ = 0 := by decide
  have h3 : u₁.comp u₂ = u₂₁ := by decide
  have h4 : u₁.loops u₂ = 0 := by decide
  rw [basis_mul_basis, basis_mul_basis, h1, h2, h3, h4, pow_zero, one_smul, one_smul]
  exact ⟨rfl, rfl⟩

/-- Every element is a combination of basis vectors: an induction principle. -/
theorem induction_on {P : TL k δ n → Prop} (x : TL k δ n) (zero : P 0)
    (basis : ∀ D, P (TL.basis k δ n D)) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (r : k) x, P x → P (r • x)) : P x := by
  have hx : x ∈ Submodule.span k (Set.range (TL.basis k δ n)) := by
    rw [(TL.basis k δ n).span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    exact basis D
  | zero => exact zero
  | add y z _ _ hy hz => exact add y z hy hz
  | smul r y _ hy => exact smul r y hy

/-! ### The coefficient of the identity diagram -/

/-- The functional is dual to the unit: it is one on the identity diagram and zero on every
other diagram. -/
theorem eps_basis (D : Diagram n n) :
    TL.eps k δ n (TL.basis k δ n D) = if D = Diagram.id n then 1 else 0 := by
  classical
  rw [TL.eps, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The values on the diagrams determine the functional. -/
theorem eq_eps (f : TL k δ n →ₗ[k] k)
    (hf : ∀ D, f (TL.basis k δ n D) = if D = Diagram.id n then 1 else 0) : f = TL.eps k δ n :=
  (TL.basis k δ n).ext fun D => by rw [hf, eps_basis]

/-- The coefficient of the identity diagram in the unit is one. -/
theorem eps_one : TL.eps k δ n 1 = 1 := by
  rw [← basis_id, eps_basis, if_pos rfl]

/-- The coefficient of the identity diagram is multiplicative: a stack of two diagrams is the
identity diagram only if both are. -/
theorem eps_mul (x y : TL k δ n) : TL.eps k δ n (x * y) = TL.eps k δ n x * TL.eps k δ n y := by
  induction x using induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | smul r x hx => simp only [smul_mul_assoc, map_smul, smul_eq_mul, hx, mul_assoc]
  | basis a =>
    induction y using induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | smul s y hy => simp only [mul_smul_comm, map_smul, smul_eq_mul, hy, mul_left_comm]
    | basis b =>
      simp only [map_smul, smul_eq_mul, basis_mul_basis, eps_basis]
      by_cases h : b.comp a = Diagram.id n
      · obtain ⟨hb, ha⟩ := Diagram.eq_id_of_comp_eq_id h
        rw [ha, hb, Diagram.loops_id_left, Diagram.id_comp]
        simp
      · have h' : ¬(a = Diagram.id n ∧ b = Diagram.id n) := by
          rintro ⟨rfl, rfl⟩
          exact h (Diagram.id_comp _)
        rw [if_neg h]
        by_cases ha : a = Diagram.id n
        · rw [if_pos ha, if_neg (fun hb => h' ⟨ha, hb⟩)]
          simp
        · rw [if_neg ha]
          simp

/-- The coefficient of the identity diagram in a generator is zero. -/
theorem eps_gen (i : ℕ) (hi : i + 1 < n) : TL.eps k δ n (TL.gen k δ i hi) = 0 := by
  rw [TL.gen, eps_basis, if_neg (Diagram.cupCap_ne_id i hi)]

/-- Over the rationals, on two strands: the coefficient of the identity in `3 + 5 u` is `3`. -/
theorem eps_three_add_five_gen :
    TL.eps ℚ 2 2 ((3 : ℚ) • (1 : TL ℚ 2 2) + (5 : ℚ) • TL.gen ℚ 2 0 (by decide)) = 3 := by
  rw [map_add, map_smul, map_smul, eps_one, eps_gen]
  norm_num

/-! ### The generators -/

/-- The generator on two strands is the basis vector of the diagram with a bottom arc and a top
arc. -/
theorem gen_two : TL.gen k δ 0 (by decide) = TL.basis k δ 2 e := by
  have h : Diagram.cupCap 0 (by decide) = e := by decide
  rw [TL.gen, h]

/-- On three strands, the generator with index `0` joins the first two strands and the
generator with index `1` joins the last two. -/
theorem gen_three :
    TL.gen k δ 0 (by decide) = TL.basis k δ 3 u₁ ∧
      TL.gen k δ 1 (by decide) = TL.basis k δ 3 u₂ := by
  have h1 : Diagram.cupCap 0 (by decide) = u₁ := by decide
  have h2 : Diagram.cupCap 1 (by decide) = u₂ := by decide
  rw [TL.gen, TL.gen, h1, h2]
  exact ⟨rfl, rfl⟩

/-- A diagram whose top points `i` and `i + 1` are joined by an arc is multiplied by `δ` when
the generator with index `i` is put on top of it. -/
theorem gen_mul_basis_of_top_arc (i : ℕ) (h : i + 1 < n) (D : Diagram n n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    TL.gen k δ i h * TL.basis k δ n D = δ • TL.basis k δ n D := by
  rw [TL.gen, basis_mul_basis, Diagram.comp_cupCap_of_top_arc i h D hD,
    Diagram.loops_cupCap_of_top_arc i h D hD, pow_one]

/-- **The generator with index `i` is the tangle `E (i + 1)` of Jones**, a cup above a cap: the
diagram that is left of this tangle when its circles are removed, times `δ` to the number of
circles. -/
theorem gen_eq_jonesE (i : ℕ) (h : i + 1 < n) :
    TL.gen k δ i h = δ ^ (lin.removeCircles (PlanarAlgebraB.TangleB.jonesE n (i + 1))).2 •
      TL.basis k δ n (lin.removeCircles (PlanarAlgebraB.TangleB.jonesE n (i + 1))).1 :=
  (Published.Links.FlatTangles.ofFlat_jonesE δ h).symm

/-- The square of a generator is `δ` times the generator. -/
theorem gen_mul_self (i : ℕ) (h : i + 1 < n) :
    TL.gen k δ i h * TL.gen k δ i h = δ • TL.gen k δ i h :=
  gen_mul_basis_of_top_arc i h (Diagram.cupCap i h) (cupCapPartner_inr_left i h)

/-- Over the rationals with loop value `2`, the generator on two strands squares to twice
itself. -/
theorem gen_mul_self_two :
    TL.gen ℚ 2 0 (by decide : 0 + 1 < 2) * TL.gen ℚ 2 0 (by decide) =
      (2 : ℚ) • TL.gen ℚ 2 0 (by decide) :=
  gen_mul_self 0 (by decide)

/-- Two neighbouring generators `u`, `v` satisfy `u v u = u`. -/
theorem gen_mul_gen_mul_gen (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j = i + 1 ∨ i = j + 1) :
    TL.gen k δ i hi * TL.gen k δ j hj * TL.gen k δ i hi = TL.gen k δ i hi := by
  have hu := isPairing_cupCapPartner i hi
  have hv := isPairing_cupCapPartner j hj
  have cu := isCupCapAt_cupCapPartner i hi
  have cv := isCupCapAt_cupCapPartner j hj
  have B : (stack (cupCapPartner i hi) (cupCapPartner j hj)).2 = 0 ∧
      stack (stack (cupCapPartner i hi) (cupCapPartner j hj)).1 (cupCapPartner i hi) =
        (cupCapPartner i hi, 0) := by
    rcases hij with rfl | rfl
    · exact (stack_cupCap_braid_general hv hu cv cu).2
    · exact (stack_cupCap_braid_general hu hv cu cv).1
  obtain ⟨b1, b2⟩ := B
  have e1 : (Diagram.cupCap i hi).loops (Diagram.cupCap j hj) = 0 := b1
  have e2 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).comp (Diagram.cupCap i hi) =
      Diagram.cupCap i hi := Diagram.ext (congrArg Prod.fst b2)
  have e3 : ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)).loops (Diagram.cupCap i hi) = 0 :=
    congrArg Prod.snd b2
  rw [mul_assoc, TL.gen, TL.gen, basis_mul_basis, e1, pow_zero, one_smul, basis_mul_basis, e2, e3,
    pow_zero, one_smul]

/-- The coefficient of the identity diagram separates the generators from the unit. -/
theorem gen_ne_one [Nontrivial k] (i : ℕ) (hi : i + 1 < n) : TL.gen k δ i hi ≠ 1 := by
  intro h
  have h1 := congrArg (TL.eps k δ n) h
  rw [eps_gen, eps_one] at h1
  exact zero_ne_one h1

/-- Generators with different indices are different. -/
theorem gen_injective [Nontrivial k] {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : TL.gen k δ i hi = TL.gen k δ j hj) : i = j := by
  have h1 : Diagram.cupCap i hi = Diagram.cupCap j hj := (TL.basis k δ n).injective h
  have h2 : cupCapPartner j hj (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩ := by
    rw [← cupCapPartner_inl_left i hi]
    exact (congrArg (fun D : Diagram n n => D.1 (inl ⟨i, by omega⟩)) h1).symm
  by_contra hne
  by_cases h3 : i = j + 1
  · subst h3
    rw [cupCapPartner_inl_right j hj] at h2
    have h4 : j = j + 1 + 1 := congrArg Fin.val (Sum.inl_injective h2)
    omega
  · rw [cupCapPartner_inl_of_ne j hj ⟨i, by omega⟩ hne h3] at h2
    cases h2

/-- The generators on three strands do not commute. -/
theorem gen_mul_gen_ne :
    TL.gen ℚ 2 0 (by decide : 0 + 1 < 3) * TL.gen ℚ 2 1 (by decide) ≠
      TL.gen ℚ 2 1 (by decide) * TL.gen ℚ 2 0 (by decide) := by
  rw [gen_three.1, gen_three.2, basis_u₁_mul_basis_u₂.1, basis_u₁_mul_basis_u₂.2]
  intro h
  have h1 : u₁₂ = u₂₁ := (TL.basis ℚ 2 3).injective h
  exact absurd h1 (by decide)

/-! ### Adding a strand -/

/-- Adding a strand to a basis vector puts one vertical strand to the right of its diagram. -/
theorem addStrand_basis (D : Diagram n n) :
    TL.addStrand k δ n (TL.basis k δ n D) = TL.basis k δ (n + 1) (D.tensor (Diagram.id 1)) := by
  rw [basis_apply, basis_apply]
  show tensorLin (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.id 1) 1) = _
  rw [tensorLin_single_single, mul_one]

/-- Adding a strand preserves the unit. -/
theorem addStrand_one : TL.addStrand k δ n 1 = 1 := by
  rw [← basis_id, addStrand_basis, Diagram.tensor_id, basis_id]

/-- Adding a strand preserves products. -/
theorem addStrand_mul (x y : TL k δ n) :
    TL.addStrand k δ n (x * y) = TL.addStrand k δ n x * TL.addStrand k δ n y := by
  have key : ∀ x y : Diagram n n →₀ k,
      tensorLin (compose δ y x) (Finsupp.single (Diagram.id 1) 1) =
        compose δ (tensorLin y (Finsupp.single (Diagram.id 1) 1))
          (tensorLin x (Finsupp.single (Diagram.id 1) 1)) := by
    intro x y
    rw [compose_tensorLin, compose_id_left]
  exact key x y

/-- Adding a strand keeps the index of a generator: the new strand is the last one. -/
theorem addStrand_gen (i : ℕ) (h : i + 1 < n) :
    TL.addStrand k δ n (TL.gen k δ i h) = TL.gen k δ i (Nat.lt_succ_of_lt h) := by
  rw [TL.gen, addStrand_basis, Diagram.cupCap_tensor_id, TL.gen]

/-- Adding a strand to the generator on two strands gives the diagram on three strands that
joins the first two strands, and not the one that joins the last two. -/
theorem addStrand_gen_two :
    TL.addStrand ℚ 2 2 (TL.gen ℚ 2 0 (by decide)) = TL.basis ℚ 2 3 u₁ ∧
      TL.addStrand ℚ 2 2 (TL.gen ℚ 2 0 (by decide)) ≠ TL.basis ℚ 2 3 u₂ := by
  rw [addStrand_gen, gen_three.1]
  refine ⟨rfl, fun h => ?_⟩
  have h1 : u₁ = u₂ := (TL.basis ℚ 2 3).injective h
  exact absurd h1 (by decide)

/-- A diagram is determined by the diagram with one more vertical strand on its right. -/
theorem tensor_id_injective {a b : Diagram n n}
    (h : a.tensor (Diagram.id 1) = b.tensor (Diagram.id 1)) : a = b := by
  apply Diagram.ext
  have h1 : tensorPartner a.1 (idPartner 1) = tensorPartner b.1 (idPartner 1) :=
    congrArg Subtype.val h
  funext w
  have h2 := congrFun h1 (tensorEquiv n n 1 1 (inl w))
  rw [tensorPartner_apply, tensorPartner_apply, Sum.map_inl, Sum.map_inl] at h2
  exact Sum.inl_injective ((tensorEquiv n n 1 1).injective h2)

/-- Adding a strand is injective: the algebra on `n` strands lies in that on `n + 1` strands. -/
theorem addStrand_injective : Function.Injective (TL.addStrand k δ n) := by
  have key : ∀ x : Diagram n n →₀ k, tensorLin x (Finsupp.single (Diagram.id 1) (1 : k)) =
      Finsupp.mapDomain (fun D : Diagram n n => D.tensor (Diagram.id 1)) x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, Finsupp.mapDomain_add]
    | single a r => rw [tensorLin_single_single, Finsupp.mapDomain_single, mul_one]
  intro x y h
  have h' : Finsupp.mapDomain (fun D : Diagram n n => D.tensor (Diagram.id 1))
      (show Diagram n n →₀ k from x) =
      Finsupp.mapDomain (fun D : Diagram n n => D.tensor (Diagram.id 1))
        (show Diagram n n →₀ k from y) := by
    rw [← key, ← key]
    exact h
  exact Finsupp.mapDomain_injective (fun a b => tensor_id_injective) h'

/-- Adding a strand does not change the coefficient of the identity diagram. -/
theorem eps_addStrand (x : TL k δ n) :
    TL.eps k δ (n + 1) (TL.addStrand k δ n x) = TL.eps k δ n x := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]
  | basis D => simp only [addStrand_basis, eps_basis, Diagram.tensor_id_eq_id_iff]

/-- The last generator commutes with everything that lies on the strands before its two. -/
theorem gen_mul_addStrand_addStrand (x : TL k δ n) :
    TL.gen k δ n (Nat.lt_succ_self (n + 1)) * TL.addStrand k δ (n + 1) (TL.addStrand k δ n x) =
      TL.addStrand k δ (n + 1) (TL.addStrand k δ n x) *
        TL.gen k δ n (Nat.lt_succ_self (n + 1)) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | smul r x hx => simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  | basis D =>
    simp only [addStrand_basis]
    obtain ⟨c1, c2⟩ := stack_cupCap_comm D.isPairing
      (isPairing_cupCapPartner n (Nat.lt_succ_self (n + 1)))
      (isCupCapAt_cupCapPartner n (Nat.lt_succ_self (n + 1)))
    rw [TL.gen, basis_mul_basis, basis_mul_basis]
    have e : stack ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).1
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).1 =
        stack (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).1
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).1 := c1.trans c2.symm
    have e1 : ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).comp
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) =
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).comp
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)) :=
      Diagram.ext (congrArg Prod.fst e)
    have e2 : ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).loops
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) =
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).loops
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)) :=
      congrArg Prod.snd e
    rw [e1, e2]

/-- Generators that are not neighbours commute. -/
theorem gen_mul_gen_comm (i j : ℕ) (hj : j + 1 < n) (hij : i + 1 < j) :
    TL.gen k δ i (by omega) * TL.gen k δ j hj = TL.gen k δ j hj * TL.gen k δ i (by omega) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : j + 1 < m
    · have h1 := ih h
      have h2 := congrArg (TL.addStrand k δ m) h1
      rwa [addStrand_mul, addStrand_mul, addStrand_gen, addStrand_gen] at h2
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      obtain rfl : j = p := by omega
      have h3 := gen_mul_addStrand_addStrand (k := k) (δ := δ) (TL.gen k δ i (by omega : i + 1 < j))
      rw [addStrand_gen, addStrand_gen] at h3
      exact h3.symm

/-! ### The coefficient of the identity on the idempotent on two strands -/

/-- On two strands with an invertible loop value, the Jones–Wenzl idempotent `1 - δ⁻¹ u` has
coefficient of the identity `1`, is killed by the generator, and absorbs every element on either
side through the coefficient of the identity: `x (1 - δ⁻¹ u) = ε(x) (1 - δ⁻¹ u) = (1 - δ⁻¹ u) x`. -/
theorem eps_jonesWenzl_two (δ' : k) (hδ : δ * δ' = 1) :
    TL.eps k δ 2 (1 - δ' • TL.gen k δ 0 (by decide)) = 1 ∧
      TL.gen k δ 0 (by decide) * (1 - δ' • TL.gen k δ 0 (by decide) : TL k δ 2) = 0 ∧
      (∀ x : TL k δ 2, x * (1 - δ' • TL.gen k δ 0 (by decide)) =
        TL.eps k δ 2 x • (1 - δ' • TL.gen k δ 0 (by decide) : TL k δ 2)) ∧
      ∀ x : TL k δ 2, (1 - δ' • TL.gen k δ 0 (by decide)) * x =
        TL.eps k δ 2 x • (1 - δ' • TL.gen k δ 0 (by decide) : TL k δ 2) := by
  have hgg : TL.gen k δ 0 (by decide : 0 + 1 < 2) * TL.gen k δ 0 (by decide) =
      δ • TL.gen k δ 0 (by decide) := gen_mul_self 0 (by decide)
  have h0 : TL.gen k δ 0 (by decide : 0 + 1 < 2) * (1 - δ' • TL.gen k δ 0 (by decide)) = 0 := by
    rw [mul_sub, mul_one, mul_smul_comm, hgg, smul_smul, mul_comm δ' δ, hδ, one_smul, sub_self]
  have h0' : (1 - δ' • TL.gen k δ 0 (by decide)) * TL.gen k δ 0 (by decide : 0 + 1 < 2) = 0 := by
    rw [sub_mul, one_mul, smul_mul_assoc, hgg, smul_smul, mul_comm δ' δ, hδ, one_smul, sub_self]
  have hD : ∀ D : Diagram 2 2, D = Diagram.id 2 ∨ D = Diagram.cupCap 0 (by decide) := by decide
  have hg : TL.basis k δ 2 (Diagram.cupCap 0 (by decide)) = TL.gen k δ 0 (by decide) := rfl
  refine ⟨?_, h0, fun x => ?_, fun x => ?_⟩
  · rw [map_sub, map_smul, eps_one, eps_gen, smul_zero, sub_zero]
  · induction x using induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
    | smul c x hx => rw [smul_mul_assoc, hx, map_smul, smul_assoc]
    | basis D =>
      rcases hD D with rfl | rfl
      · rw [basis_id, one_mul, eps_one, one_smul]
      · rw [hg, h0, eps_gen, zero_smul]
  · induction x using induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
    | smul c x hx => rw [mul_smul_comm, hx, map_smul, smul_assoc]
    | basis D =>
      rcases hD D with rfl | rfl
      · rw [basis_id, mul_one, eps_one, one_smul]
      · rw [hg, h0', eps_gen, zero_smul]

/-! ### The generators generate the algebra -/

/-- **Every diagram is a word in the generators** (Ridout–Saint-Aubin, Lemma 2.1), with no power
of the loop value: each basis vector is the product of a list of generators. -/
theorem exists_prod_gen_eq_basis (D : Diagram n n) :
    ∃ L : List (Fin (n - 1)),
      (L.map fun j : Fin (n - 1) => TL.gen k δ (j : ℕ) (Nat.add_lt_of_lt_sub j.isLt)).prod =
        TL.basis k δ n D := by
  induction D using Diagram.induction_cupCap with
  | hid => exact ⟨[], by rw [List.map_nil, List.prod_nil, basis_id]⟩
  | hstep d i hi ih hloop =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨⟨i, Nat.lt_sub_of_add_lt hi⟩ :: L, ?_⟩
    rw [List.map_cons, List.prod_cons, hL, TL.gen, basis_mul_basis, hloop, pow_zero, one_smul]

/-- **The generators generate the Temperley–Lieb algebra**: the subalgebra generated by
`u₁, …, u_{n-1}` is the whole algebra. -/
theorem adjoin_gen_eq_top :
    Algebra.adjoin k {x : TL k δ n | ∃ (i : ℕ) (hi : i + 1 < n), x = TL.gen k δ i hi} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine induction_on x (zero_mem _) (fun D => ?_) (fun x y hx hy => add_mem hx hy)
    (fun r x hx => Subalgebra.smul_mem _ hx r)
  obtain ⟨L, hL⟩ := exists_prod_gen_eq_basis (k := k) (δ := δ) D
  rw [← hL]
  refine Subalgebra.list_prod_mem _ fun y hy => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact Algebra.subset_adjoin ⟨j, _, rfl⟩

/-- Two algebra maps out of the Temperley–Lieb algebra that agree on the generators are
equal. -/
theorem algHom_ext_gen {A : Type*} [Semiring A] [Algebra k A] {f g : TL k δ n →ₐ[k] A}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen k δ i hi) = g (TL.gen k δ i hi)) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_gen_eq_top ?_
  rintro x ⟨i, hi, rfl⟩
  exact h i hi

/-! ### The relations of the generators are complete -/

/-- **The relations of the generators are complete** (Kuperberg: `eᵢ eⱼ = eⱼ eᵢ` for
`i ≠ j ± 1`, `eᵢ eᵢ±₁ eᵢ = eᵢ`, `eᵢ² = δ eᵢ` is a complete set of relations; Ridout and
Saint-Aubin: the diagram algebra is the algebra presented by generators `uᵢ` with these
relations): for elements `b 0, …, b (n - 2)` of any algebra that satisfy the relations there is
exactly one homomorphism of algebras that sends the generator with index `i` to `b i`. -/
theorem existsUnique_algHom_gen {B : Type*} [Semiring B] [Algebra k B] (b : ℕ → B)
    (hsq : ∀ i, i + 1 < n → b i * b i = δ • b i)
    (hbraid : ∀ i j, i + 1 < n → j + 1 < n → (i = j + 1 ∨ j = i + 1) → b i * b j * b i = b i)
    (hcomm : ∀ i j, i + 1 < n → j + 1 < n → i + 1 < j → b i * b j = b j * b i) :
    ∃! f : TL k δ n →ₐ[k] B, ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen k δ i hi) = b i := by
  obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (k := k) (δ := δ) (n := n) b hsq hbraid hcomm
  exact ⟨f, hf, fun g hg => algHom_ext_gen fun i hi => (hg i hi).trans (hf i hi).symm⟩

/-- When `δ' = -δ`, the negatives of the generators for the loop value `δ'` satisfy the
relations for the loop value `δ`, so that `uᵢ ↦ -uᵢ` is a homomorphism of algebras. -/
theorem exists_algHom_gen_neg (δ' : k) (h : δ' = -δ) (n : ℕ) :
    ∃ f : TL k δ n →ₐ[k] TL k δ' n, ∀ (i : ℕ) (hi : i + 1 < n),
      f (TL.gen k δ i hi) = -TL.gen k δ' i hi := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_gen (k := k) (δ := δ) (n := n)
    (fun i => if hi : i + 1 < n then -TL.gen k δ' i hi else 0)
    (fun i hi => by
      rw [dif_pos hi, neg_mul_neg, gen_mul_self, smul_neg, ← neg_smul, h])
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj, neg_mul_neg, mul_neg,
        gen_mul_gen_mul_gen i j hi hj hij.symm])
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj, neg_mul_neg, neg_mul_neg]
      exact gen_mul_gen_comm i j hj hij)
  exact ⟨f, fun i hi => by rw [hf i hi, dif_pos hi]⟩

/-- The map `uᵢ ↦ -uᵢ` defines an isomorphism between the algebras on `n` strands with the
parameters `δ` and `-δ` (Ridout and Saint-Aubin). -/
theorem exists_algEquiv_gen_neg (n : ℕ) :
    ∃ φ : TL k δ n ≃ₐ[k] TL k (-δ) n, ∀ (i : ℕ) (hi : i + 1 < n),
      φ (TL.gen k δ i hi) = -TL.gen k (-δ) i hi := by
  obtain ⟨f, hf⟩ := exists_algHom_gen_neg (δ := δ) (-δ) rfl n
  obtain ⟨g, hg⟩ := exists_algHom_gen_neg (δ := -δ) δ (neg_neg δ).symm n
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · exact algHom_ext_gen fun i hi => by
      rw [AlgHom.comp_apply, hg i hi, map_neg, hf i hi, neg_neg, AlgHom.id_apply]
  · exact algHom_ext_gen fun i hi => by
      rw [AlgHom.comp_apply, hf i hi, map_neg, hg i hi, neg_neg, AlgHom.id_apply]

/-- The algebra on `n` strands has an automorphism that exchanges the generators with the
indices `i` and `n - 2 - i` (in the numbering of Ridout and Saint-Aubin, which starts at `1`:
`uᵢ ↦ u_{n-i}`), the reflection of the diagrams that exchanges the first and the last strand;
it is an involution. -/
theorem exists_algEquiv_gen_reflect (n : ℕ) :
    ∃ φ : TL k δ n ≃ₐ[k] TL k δ n,
      (∀ (i : ℕ) (hi : i + 1 < n), φ (TL.gen k δ i hi) = TL.gen k δ (n - 2 - i) (by omega)) ∧
      ∀ x, φ (φ x) = x := by
  have hcongr : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i = j →
      TL.gen k δ i hi = TL.gen k δ j hj := by
    intro i j hi hj h
    subst h
    rfl
  obtain ⟨f, hf, -⟩ := existsUnique_algHom_gen (k := k) (δ := δ) (n := n) (B := TL k δ n)
    (fun i => if hi : i + 1 < n then TL.gen k δ (n := n) (n - 2 - i) (by omega) else 0)
    (fun i hi => by
      rw [dif_pos hi]
      exact gen_mul_self _ _)
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj]
      exact gen_mul_gen_mul_gen _ _ _ _ (by omega))
    (fun i j hi hj hij => by
      rw [dif_pos hi, dif_pos hj]
      exact (gen_mul_gen_comm (n - 2 - j) (n - 2 - i) _ (by omega)).symm)
  have hf' : ∀ (i : ℕ) (hi : i + 1 < n),
      f (TL.gen k δ i hi) = TL.gen k δ (n - 2 - i) (by omega) := fun i hi => by
    rw [hf i hi, dif_pos hi]
  have hff : f.comp f = AlgHom.id k (TL k δ n) :=
    algHom_ext_gen fun i hi => by
      rw [AlgHom.comp_apply, hf' i hi, hf' (n - 2 - i) (by omega), AlgHom.id_apply]
      exact hcongr _ _ _ _ (by omega)
  exact ⟨AlgEquiv.ofAlgHom f f hff hff, hf', fun x => congrArg (fun g => g x) hff⟩

/-! ### The generators written out, upside down, and rescaled -/

/-- The generator with index `i` on any number of strands, written out: it is the basis vector
of a diagram that joins the bottom points `i` and `i + 1`, joins the top points `i` and `i + 1`,
and joins every other bottom point to the top point above it; turned upside down, this diagram
is the same diagram. -/
theorem gen_eq_basis_arcs (i : ℕ) (hi : i + 1 < n) :
    ∃ D : Diagram n n, TL.gen k δ i hi = TL.basis k δ n D ∧
      D.1 (inl ⟨i, Nat.lt_of_succ_lt hi⟩) = inl ⟨i + 1, hi⟩ ∧
      D.1 (inr ⟨i, Nat.lt_of_succ_lt hi⟩) = inr ⟨i + 1, hi⟩ ∧
      (∀ j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 → D.1 (inl j) = inr j) ∧ D.flip = D :=
  ⟨Diagram.cupCap i hi, rfl, cupCapPartner_inl_left i hi, cupCapPartner_inr_left i hi,
    fun j h1 h2 => cupCapPartner_inl_of_ne i hi j h1 h2, Diagram.flip_cupCap i hi⟩

/-- Turning the diagrams upside down is a linear involution of the algebra that sends the basis
vector of a diagram to that of the reflected diagram and reverses products, and it fixes every
generator: `uᵢ* = uᵢ`. -/
theorem flip_gen (i : ℕ) (hi : i + 1 < n) :
    TL.flip (TL.gen k δ i hi) = TL.gen k δ i hi ∧
      (∀ D : Diagram n n, TL.flip (TL.basis k δ n D) = TL.basis k δ n D.flip) ∧
      (∀ x y : TL k δ n, TL.flip (x * y) = TL.flip y * TL.flip x) ∧
      ∀ x : TL k δ n, TL.flip (TL.flip x) = x :=
  ⟨TL.flip_gen i hi, TL.flip_basis, TL.flip_mul, TL.flip_flip⟩

/-- The generators are multiples of projections: when the loop value is invertible, the
rescaled generator `δ⁻¹ uᵢ` is an idempotent fixed by turning upside down. -/
theorem smul_gen_mul_smul_gen (δ' : k) (hδ : δ * δ' = 1) (i : ℕ) (hi : i + 1 < n) :
    (δ' • TL.gen k δ i hi) * (δ' • TL.gen k δ i hi) = δ' • TL.gen k δ i hi ∧
      TL.flip (δ' • TL.gen k δ i hi) = δ' • TL.gen k δ i hi := by
  refine ⟨?_, ?_⟩
  · rw [smul_mul_smul_comm, gen_mul_self, smul_smul, mul_assoc, mul_comm δ' δ, hδ, mul_one]
  · rw [map_smul, TL.flip_gen]

/-! ### The coefficient of the identity: arcs on one side, and the idempotents of Jones and Wenzl -/

/-- A diagram other than the identity has an arc joining two neighbouring top points, so an arc
with both end points on one side; these are exactly the diagrams on which the coefficient of the
identity vanishes (Costantino and Lê, Example 3.8). -/
theorem eps_basis_eq_zero_iff [Nontrivial k] (D : Diagram n n) :
    TL.eps k δ n (TL.basis k δ n D) = 0 ↔
      ∃ (i : ℕ) (hi : i + 1 < n), D.1 (inr ⟨i, Nat.lt_of_succ_lt hi⟩) = inr ⟨i + 1, hi⟩ := by
  rw [eps_basis]
  constructor
  · intro h
    have hD : D ≠ Diagram.id n := by
      rintro rfl
      rw [if_pos rfl] at h
      exact one_ne_zero h
    exact Diagram.exists_inr_succ_of_ne_id hD
  · rintro ⟨i, hi, h⟩
    have hD : D ≠ Diagram.id n := by
      rintro rfl
      cases h
    rw [if_neg hD]

/-- Every element differs from its coefficient of the identity by an element of the two-sided
ideal generated by the generators. -/
theorem sub_eps_smul_one_mem_span (x : TL k δ n) :
    x - TL.eps k δ n x • (1 : TL k δ n) ∈
      TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = TL.gen k δ i hi} :=
  TL.sub_eps_smul_one_mem_span x

/-- **Proposition 3.7 of Costantino and Lê on every number of strands**: when the values
`Δ 0, …, Δ (n - 1)` of the Chebyshev polynomials at the loop value (the quantum integers
`[1], …, [n]` up to sign) are invertible, the `n`-th Jones–Wenzl idempotent `JWₙ` of Wenzl's
recursion has coefficient of the identity `1` and absorbs every element on either side through
the coefficient of the identity: `JWₙ x = ε(x) JWₙ = x JWₙ`; in particular it is an idempotent. -/
theorem eps_jonesWenzl_absorbing
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) (x : TL k δ n) :
    TL.eps k δ n (jonesWenzl k δ n) = 1 ∧
      jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n ∧
      x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n ∧
      jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n :=
  ⟨eps_jonesWenzl δ n, jonesWenzl_mul hΔ x, mul_jonesWenzl hΔ x, jonesWenzl_mul_self hΔ⟩

/-! ### Link states -/

/-- The vectors of the diagram basis are as many as the `(2n, n)`-link states of Ridout and
Saint-Aubin, the crossingless matchings of `2n` points on one line, which are the diagrams with
no bottom point and `2n` top points. -/
theorem ncard_range_basis_eq_card_linkStates [Nontrivial k] :
    (Set.range (TL.basis k δ n)).ncard = Fintype.card (Diagram 0 (2 * n)) := by
  rw [ncard_range_basis, card_diagram, if_pos ⟨n, by ring⟩, zero_add,
    Nat.mul_div_cancel_left _ two_pos]

/-! ### The rings of the sources -/

/-- The loop value `-q² - q⁻²` of Costantino and Lê, in the Laurent polynomials in `q` with
integer coefficients. -/
noncomputable def skeinLoop : LaurentPolynomial ℤ :=
  -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)

/-- The case of Costantino and Lê: over the Laurent polynomials in `q` with the loop value
`-q² - q⁻²`, the basis vector of the diagram on two strands with a bottom arc and a top arc
squares to `-q² - q⁻²` times itself. -/
theorem basis_mul_basis_skeinLoop :
    TL.basis (LaurentPolynomial ℤ) skeinLoop 2 e * TL.basis (LaurentPolynomial ℤ) skeinLoop 2 e =
      (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) •
        TL.basis (LaurentPolynomial ℤ) skeinLoop 2 e := by
  rw [← gen_two]
  exact gen_mul_self 0 (by decide)

/-- The case of Costantino and Lê: over the Laurent polynomials in `q` with the loop value
`-q² - q⁻²`, the coefficient of the identity in `q • 1 + q⁻¹ • u` is `q`. -/
theorem eps_skeinLoop :
    TL.eps (LaurentPolynomial ℤ) skeinLoop 2
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
            (1 : TL (LaurentPolynomial ℤ) skeinLoop 2) +
          (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
            TL.basis (LaurentPolynomial ℤ) skeinLoop 2 e) =
      LaurentPolynomial.T 1 := by
  rw [map_add, map_smul, map_smul, eps_one, ← gen_two, eps_gen, smul_zero, add_zero, smul_eq_mul,
    mul_one]

/-- The case of Ridout and Saint-Aubin: over the complex numbers with any loop value `β`, a
generator squares to `β` times itself. -/
theorem gen_mul_self_complex (β : ℂ) (i : ℕ) (h : i + 1 < n) :
    TL.gen ℂ β i h * TL.gen ℂ β i h = β • TL.gen ℂ β i h :=
  gen_mul_self i h

/-- The case of Kuperberg: over the Laurent polynomials in `q` with the loop value
`-[2] = -q - q⁻¹`, a generator squares to `-[2]` times itself. -/
theorem gen_mul_self_laurent (i : ℕ) (h : i + 1 < n) :
    TL.gen (LaurentPolynomial ℤ) (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) i h *
        TL.gen (LaurentPolynomial ℤ) (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) i h =
      (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        TL.gen (LaurentPolynomial ℤ) (-LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) i h :=
  gen_mul_self i h

end TemperleyLiebB.AlgebraSanity
