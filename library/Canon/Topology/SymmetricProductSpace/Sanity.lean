/-
Tests of the symmetric product of a topological space.
-/
import Canon.Topology.SymmetricProductSpace
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests of the symmetric product

* The map `π` is a quotient map: it is onto, and a set of unordered tuples is open exactly when
  its preimage in `X ^ n` is open.
* Two tuples have the same image exactly when one is the other with its coordinates permuted, so
  that `Sym^n(X)` is the orbit space of the symmetric group; the orbit space with its quotient
  topology is homeomorphic to it, compatibly with the two quotient maps.
* Small cases: `Sym^0(X)` is a point, `Sym^1(X)` is `X`, and `Sym^2(ℂ)` is homeomorphic to `ℂ²`
  by the sum and the product of an unordered pair.
* Counting: for a space with two points `Sym^2` has three points, not four (ordered pairs) and
  not one (pairs of distinct points); `π` is not injective.
-/

namespace SymmetricProductSpaceSanity

open Topology

/-- The topology of the symmetric product, made available to the statements below. -/
local instance symTopology (X : Type) [TopologicalSpace X] (n : ℕ) : TopologicalSpace (Sym X n) :=
  (symmetricProduct X n).1

namespace Aux

open Function

/-- The multiset of the entries of a tuple, as a point of `Sym X n`. -/
def π {X : Type*} {n : ℕ} (v : Fin n → X) : Sym X n :=
  Sym.ofVector (List.Vector.ofFn v)

section General

variable {X : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- Agreement with `Sym.ofVector ∘ List.Vector.ofFn`: the multiset underlying `π v` is the
multiset of the values `v 0, …, v (n - 1)`. -/
theorem val_π {n : ℕ} (v : Fin n → X) :
    Subtype.val (π v) = (List.ofFn v : Multiset X) := by
  change ((List.Vector.ofFn v).toList : Multiset X) = _
  rw [List.Vector.toList_ofFn]

omit [TopologicalSpace X] in
/-- The number of entries of `List.ofFn v` equal to `x` is the number of `i` with `v i = x`
(plumbing for `π_eq_π_iff`; pure Mathlib). -/
theorem count_val_π {n : ℕ} [DecidableEq X] (v : Fin n → X) (x : X) :
    Multiset.count x (List.ofFn v : Multiset X) = Fintype.card {i // v i = x} := by
  rw [← Fin.univ_val_map, Multiset.count_map, Fintype.card_subtype, Finset.card_def,
    Finset.filter_val]
  simp only [@eq_comm _ x]

omit [TopologicalSpace X] in
/-- the quotient map `π` is onto. -/
theorem π_surjective (n : ℕ) : Surjective (π : (Fin n → X) → Sym X n) := by
  rintro ⟨m, hm⟩
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = n := by simpa using hm
  subst hl
  exact ⟨l.get, Subtype.ext (by rw [val_π, List.ofFn_get]; rfl)⟩

/-- `π` is a quotient map for the topology of `Sym^n(X)`. -/
theorem isQuotientMap_π (n : ℕ) :
    Topology.IsQuotientMap (π : (Fin n → X) → Sym X n) :=
  ⟨⟨rfl⟩, π_surjective n⟩

omit [TopologicalSpace X] in
/-- `π v = π w` exactly when `w = v ∘ σ` for a permutation `σ` of the `n` letters, so
`Sym^n(X)` is the orbit space of the symmetric group acting on `X^{×n}`. -/
theorem π_eq_π_iff {n : ℕ} (v w : Fin n → X) :
    π v = π w ↔ ∃ σ : Equiv.Perm (Fin n), w = v ∘ σ := by
  classical
  have key : π v = π w ↔ (List.ofFn v : Multiset X) = List.ofFn w := by
    rw [← val_π, ← val_π]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [key]
  constructor
  · intro h
    have hc : ∀ x, Fintype.card {i // w i = x} = Fintype.card {i // v i = x} := fun x => by
      rw [← count_val_π w, ← count_val_π v, h]
    let e : ∀ x, {i // w i = x} ≃ {i // v i = x} := fun x => Fintype.equivOfCardEq (hc x)
    exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨σ, rfl⟩
    exact Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm v).symm

omit [TopologicalSpace X] in
/-- every point of `Sym^0(X)` is `π` of the empty tuple. -/
theorem eq_π_elim0 (s : Sym X 0) : s = π Fin.elim0 := by
  apply Subtype.ext
  rw [val_π, List.ofFn_zero, Multiset.coe_nil]
  exact Multiset.card_eq_zero.1 (Subtype.property s)

/-- at `n = 1` the quotient map `π : X^{×1} → Sym^1(X)` is a homeomorphism. -/
theorem isHomeomorph_π_one : IsHomeomorph (π : (Fin 1 → X) → Sym X 1) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨isQuotientMap_π 1, fun v w h => ?_⟩
  obtain ⟨σ, rfl⟩ := (π_eq_π_iff v w).1 h
  funext i
  exact congrArg v (Subsingleton.elim i (σ i))

end General

/-- Vieta's map in degree two, `(a, b) ↦ (a + b, a b)`: the coefficients `s, p` of
`X² − s X + p = (X − a)(X − b)`. -/
def vietaTwo (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![v 0 + v 1, v 0 * v 1]

/-- A root `z` of `z² − s z + p` has `‖z‖ ≤ 1 + ‖s‖ + ‖p‖`. -/
theorem norm_le_of_mul_self_eq {z s p : ℂ} (h : z * z = s * z - p) :
    ‖z‖ ≤ 1 + ‖s‖ + ‖p‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · linarith [norm_nonneg s, norm_nonneg p]
  · replace hz := not_le.1 hz
    have h1 : ‖z‖ * ‖z‖ ≤ ‖s‖ * ‖z‖ + ‖p‖ := by
      rw [← norm_mul, h, ← norm_mul]
      exact norm_sub_le _ _
    nlinarith [norm_nonneg s, norm_nonneg p, mul_le_mul_of_nonneg_left hz.le (norm_nonneg p)]

/-- Vieta's map is continuous. -/
theorem continuous_vietaTwo : Continuous vietaTwo :=
  continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 0).add (continuous_apply 1)
    · exact (continuous_apply 0).mul (continuous_apply 1)

/-- Vieta's map is proper: the roots are bounded by the coefficients. -/
theorem isProperMap_vietaTwo : IsProperMap vietaTwo := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_vietaTwo, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_vietaTwo)
    ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 1 + R + R)).subset ?_)
  intro v hv
  have hc := hR hv
  rw [Metric.mem_closedBall, dist_zero_right] at hc ⊢
  have h0 : ‖v 0 + v 1‖ ≤ R := (norm_le_pi_norm (vietaTwo v) 0).trans hc
  have h1 : ‖v 0 * v 1‖ ≤ R := (norm_le_pi_norm (vietaTwo v) 1).trans hc
  have hR0 : 0 ≤ R := (norm_nonneg _).trans h0
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  fin_cases i
  · have := norm_le_of_mul_self_eq (z := v 0) (s := v 0 + v 1) (p := v 0 * v 1) (by ring)
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · have := norm_le_of_mul_self_eq (z := v 1) (s := v 0 + v 1) (p := v 0 * v 1) (by ring)
    simp only [Fin.mk_one, Fin.isValue]
    linarith

/-- The coefficient map `Sym^2(ℂ) → ℂ²`: an unordered pair `{a, b}` goes to the sum and the
product of its entries, the coefficients of `X² − (a + b) X + a b`. -/
noncomputable def symTwoVieta (s : Sym ℂ 2) : Fin 2 → ℂ :=
  ![(Subtype.val s : Multiset ℂ).sum, (Subtype.val s : Multiset ℂ).prod]

/-- on `π (a, b)` the coefficient map is Vieta's map. -/
theorem symTwoVieta_π (v : Fin 2 → ℂ) : symTwoVieta (π v) = vietaTwo v := by
  change ![(Subtype.val (π v) : Multiset ℂ).sum, (Subtype.val (π v) : Multiset ℂ).prod] = _
  rw [val_π]
  simp [vietaTwo, List.ofFn_succ]

/-- two unordered pairs with the same sum and product are equal. -/
theorem symTwoVieta_injective : Injective symTwoVieta := by
  intro s t h
  obtain ⟨v, rfl⟩ := π_surjective 2 s
  obtain ⟨w, rfl⟩ := π_surjective 2 t
  rw [symTwoVieta_π, symTwoVieta_π] at h
  have hs : v 0 + v 1 = w 0 + w 1 := congrFun h 0
  have hp : v 0 * v 1 = w 0 * w 1 := congrFun h 1
  have hq : (w 0 - v 0) * (w 0 - v 1) = 0 := by linear_combination (-w 0) * hs + hp
  rcases mul_eq_zero.1 hq with h0 | h0
  · have e0 : w 0 = v 0 := sub_eq_zero.1 h0
    have e1 : w 1 = v 1 := by linear_combination -hs - e0
    exact (π_eq_π_iff v w).2 ⟨1, funext fun i => by fin_cases i <;> simp [e0, e1]⟩
  · have e0 : w 0 = v 1 := sub_eq_zero.1 h0
    have e1 : w 1 = v 0 := by linear_combination -hs - e0
    exact (π_eq_π_iff v w).2
      ⟨Equiv.swap 0 1, funext fun i => by fin_cases i <;> simp [e0, e1]⟩

/-- every pair `(s, p)` is the sum and product of the roots of `X² − s X + p`. -/
theorem symTwoVieta_surjective : Surjective symTwoVieta := by
  intro c
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -c 0) (c := c 1) one_ne_zero
    (IsAlgClosed.exists_eq_mul_self _)
  refine ⟨π ![x, c 0 - x], ?_⟩
  rw [symTwoVieta_π]
  funext i
  fin_cases i
  · simp [vietaTwo]
  · simp only [vietaTwo, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination -hx

/-- The coefficient map `{a, b} ↦ (a + b, a b)` is a homeomorphism
`Sym^2(ℂ) → ℂ²` for the quotient topology, and on `π (a, b)` its value is `(a + b, a b)`. -/
theorem isHomeomorph_symTwoVieta :
    IsHomeomorph symTwoVieta ∧ ∀ a b : ℂ, symTwoVieta (π ![a, b]) = ![a + b, a * b] := by
  have hcomp : symTwoVieta ∘ π = vietaTwo := funext symTwoVieta_π
  refine ⟨isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨(isQuotientMap_π 2).continuous_iff.2 (hcomp ▸ continuous_vietaTwo), fun C hC => ?_,
      symTwoVieta_injective, symTwoVieta_surjective⟩, fun a b => symTwoVieta_π _⟩
  rw [← Set.image_preimage_eq C (π_surjective 2), ← Set.image_comp, hcomp]
  exact isProperMap_vietaTwo.isClosedMap _ (hC.preimage (isQuotientMap_π 2).continuous)

/-- The orbit space of the symmetric group, with the quotient topology, is homeomorphic to the
symmetric product by the map induced by `π`. -/
theorem exists_homeomorph_orbit {X : Type} [TopologicalSpace X] (n : ℕ) :
    ∃ e : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → X) ≃ₜ
        Sym X n,
      ∀ v : Fin n → X, e (Quotient.mk (MulAction.orbitRel _ _) v) = π v := by
  let f : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → X) →
      Sym X n :=
    Quotient.lift π fun a b h => by
      obtain ⟨g, rfl⟩ := h
      exact ((π_eq_π_iff b (g • b)).2 ⟨DomMulAct.mk.symm g, rfl⟩).symm
  have hf : Continuous f :=
    isQuotientMap_quotient_mk'.continuous_iff.2 (isQuotientMap_π n).continuous
  have hq : Topology.IsQuotientMap f :=
    Topology.IsQuotientMap.of_comp continuous_quotient_mk' hf (isQuotientMap_π n)
  have hinj : Injective f := by
    rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨σ, rfl⟩ := (π_eq_π_iff a b).1 h
    refine Quotient.sound ⟨DomMulAct.mk σ⁻¹, funext fun i => ?_⟩
    simp [DomMulAct.smul_apply]
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq, hinj⟩).homeomorph, fun v => rfl⟩

end Aux

/-- The image of a tuple is the multiset of its entries. -/
theorem coe_symmetricProduct_snd_apply (X : Type) [TopologicalSpace X] (n : ℕ) (v : Fin n → X) :
    (((symmetricProduct X n).2 v : Sym X n) : Multiset X) = Multiset.map v Finset.univ.val := by
  rw [Fin.univ_val_map]
  exact Aux.val_π v

/-- The map `π` is a quotient map. -/
theorem isQuotientMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    IsQuotientMap ((symmetricProduct X n).2 : (Fin n → X) → Sym X n) :=
  Aux.isQuotientMap_π n

/-- A set of unordered tuples is open exactly when its preimage in `X ^ n` is open. -/
theorem isOpen_iff (X : Type) [TopologicalSpace X] (n : ℕ) (U : Set (Sym X n)) :
    IsOpen U ↔ IsOpen ((symmetricProduct X n).2 ⁻¹' U) :=
  (isQuotientMap X n).isOpen_preimage.symm

/-- Every unordered tuple is the image of an ordered one. -/
theorem surjective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Surjective ((symmetricProduct X n).2 : (Fin n → X) → Sym X n) :=
  Aux.π_surjective n

/-- Two tuples have the same image exactly when one is the other with its coordinates permuted:
the fibres of `π` are the orbits of the symmetric group. -/
theorem apply_eq_apply_iff (X : Type) [TopologicalSpace X] (n : ℕ) (v w : Fin n → X) :
    (symmetricProduct X n).2 v = (symmetricProduct X n).2 w ↔
      ∃ σ : Equiv.Perm (Fin n), w = v ∘ σ :=
  Aux.π_eq_π_iff v w

/-- The orbit space of the symmetric group permuting the coordinates, with its quotient topology,
is homeomorphic to the symmetric product, by a map that carries the orbit of a tuple to its
image under `π`. -/
theorem exists_homeomorph_orbitRel_quotient (X : Type) [TopologicalSpace X] (n : ℕ) :
    ∃ e : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → X) ≃ₜ Sym X n,
      ∀ v : Fin n → X, e (Quotient.mk (MulAction.orbitRel _ _) v) = (symmetricProduct X n).2 v :=
  Aux.exists_homeomorph_orbit n

/-- `Sym^0(X)` has exactly one point, whatever `X` is. -/
theorem existsUnique_zero (X : Type) [TopologicalSpace X] :
    ∃! s : Sym X 0, s = (symmetricProduct X 0).2 Fin.elim0 :=
  ⟨_, rfl, fun _ h => h⟩

/-- Every point of `Sym^0(X)` is the image of the empty tuple. -/
theorem eq_apply_elim0 (X : Type) [TopologicalSpace X] (s : Sym X 0) :
    s = (symmetricProduct X 0).2 Fin.elim0 :=
  Aux.eq_π_elim0 s

/-- For `n = 1` the map `π` is a homeomorphism, so `Sym^1(X)` is `X`. -/
theorem isHomeomorph_one (X : Type) [TopologicalSpace X] :
    IsHomeomorph ((symmetricProduct X 1).2 : (Fin 1 → X) → Sym X 1) :=
  Aux.isHomeomorph_π_one

/-- `Sym^2(ℂ)` is homeomorphic to `ℂ²`: an unordered pair of complex numbers is given by its sum
and its product, and this is a homeomorphism for the quotient topology. -/
theorem exists_homeomorph_two_complex :
    ∃ e : Sym ℂ 2 ≃ₜ (Fin 2 → ℂ),
      ∀ a b : ℂ, e ((symmetricProduct ℂ 2).2 ![a, b]) = ![a + b, a * b] :=
  ⟨IsHomeomorph.homeomorph _ Aux.isHomeomorph_symTwoVieta.1,
    Aux.isHomeomorph_symTwoVieta.2⟩

/-- The two orderings of a pair of points have the same image. -/
theorem apply_swap (X : Type) [TopologicalSpace X] (a b : X) :
    (symmetricProduct X 2).2 ![a, b] = (symmetricProduct X 2).2 ![b, a] := by
  refine (apply_eq_apply_iff X 2 _ _).2 ⟨Equiv.swap 0 1, funext fun i => ?_⟩
  fin_cases i <;> rfl

/-- The map `π` is not injective on pairs of points of a space with two points. -/
theorem not_injective_bool :
    ¬ Function.Injective ((symmetricProduct Bool 2).2 : (Fin 2 → Bool) → Sym Bool 2) := fun h => by
  have := congrFun (h (apply_swap Bool false true)) 0
  exact Bool.noConfusion this

/-- For a space with two points `Sym^2` has three points: fewer than the four ordered pairs,
more than the one pair of distinct points. -/
theorem card_bool_two : Fintype.card (Sym Bool 2) = 3 := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_bool, Nat.multichoose_eq]
  rfl

/-- On a discrete space with two points the symmetric product is discrete: the point `{a, b}`
with `a ≠ b` is open. -/
theorem isOpen_singleton_bool :
    IsOpen ({(symmetricProduct Bool 2).2 ![false, true]} : Set (Sym Bool 2)) :=
  (isOpen_iff Bool 2 _).2 (isOpen_discrete _)

end SymmetricProductSpaceSanity
