import Canon.Kirby.HandleSlide.Sanity
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Checks.KirbyColours.LevelOneColours
import Canon.Lemmas.QuantumInvariant.ColouredLinkValues
import Canon.Lemmas.QuantumInvariant.ColourLinear
import Canon.Lemmas.QuantumInvariant.LevelNegOne
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.Sl2BlockCard
import Canon.Lemmas.QuantumInvariant.TrivialColourStrong
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Published3.WRT.KirbyColour
import Canon.QuantumInvariant.WRT.Sanity

/-!
# Tests for the Kirby colours of a simple Lie algebra

* Values: existence and uniqueness; linearity in each colour; agreement with the quantum invariant
  `QuantumInvariant.IsLinkValue` for irreducible modules, and with the state sum of a braid word for
  its closure.  The unknot with any framing and the module `V_1` of `sl₂`.
* A Kirby colour that is a strong handle-slide colour is the same as a strong Kirby colour in the
  sense of `WRT.Lie.IsStrongKirbyColor`.
* Example: the trivial module is a Kirby colour at every root of unity, and a strong handle-slide
  colour at `ζ = 1`, but not at every root of unity.
* The colour `0` is a strong handle-slide colour and no Kirby colour.
* Non-example: the module `V_1` of `sl₂` is no handle-slide colour at `ζ = -1`.
-/

namespace Published3

namespace WRT

namespace Lie

open scoped Manifold
open Metric QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue
open _root_.WRT.Lie (ratParam colouredValue)
open Checks.KirbyColours (regular_of_mem_coeffRing)

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

section Value

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {κ : Fin m → (I → ℤ) → RatFunc ℂ} {z z' : ℂ}

/-- A framed link with given colours has at most one value at `ζ`. -/
theorem isColouredValue_unique (h : IsColouredValue C ζ L κ z) (h' : IsColouredValue C ζ L κ z') :
    z = z' := by
  obtain ⟨-, -, J, hJ, rfl⟩ := h
  obtain ⟨-, -, J', hJ', rfl⟩ := h'
  congr 1
  refine finsum_congr fun μ => ?_
  by_cases hμ : ∀ a, κ a (μ a) ≠ 0
  · rw [(hJ μ hμ).unique (hJ' μ hμ)]
  · push Not at hμ
    obtain ⟨a, ha⟩ := hμ
    rw [Finset.prod_eq_zero (Finset.mem_univ a) ha, zero_mul, zero_mul]

/-- Every framed link with given colours has a value at every number that is not zero. -/
theorem exists_isColouredValue (hC : C.IsFiniteType) (hζ : ζ ≠ 0) (hκ : ∀ a, IsColour C (κ a)) :
    ∃ z, IsColouredValue C ζ L κ z := by
  classical
  have h : ∀ μ : Fin m → I → ℤ, ∃ x, (∀ a, κ a (μ a) ≠ 0) → IsLinkValue C ratParam L μ x := by
    intro μ
    by_cases hμ : ∀ a, κ a (μ a) ≠ 0
    · obtain ⟨x, hx⟩ := exists_isLinkValue C ratParam hC not_isOfFinOrder_ratFuncX L μ
        fun a => (hκ a).2.1 _ (hμ a)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hμ⟩
  choose J hJ using h
  exact ⟨_, hζ, hκ, J, hJ, rfl⟩

/-- A single module of dominant highest weight is a colour. -/
theorem isColour_single {μ : I → ℤ} (hμ : C.IsDominant μ) : IsColour C (Pi.single μ 1) := by
  classical
  refine ⟨(Set.finite_singleton μ).subset Pi.support_single_subset, fun ν hν => ?_, fun ν => ?_⟩
  · rwa [Set.eq_of_mem_singleton (Pi.support_single_subset hν)]
  · rw [Pi.single_apply]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]

/-- **Irreducible modules.**  When the components carry single modules `V_μ`, the value is the one
at `ζ` of the quantum invariant of the link with these modules. -/
theorem isColouredValue_single_iff (hζ : ζ ≠ 0) {μ : Fin m → I → ℤ} (hμ : ∀ a, C.IsDominant (μ a))
    {x : RatFunc ℂ} (hx : IsLinkValue C ratParam L μ x) :
    IsColouredValue C ζ L (fun a => Pi.single (μ a) 1) z ↔ z = RatFunc.eval (RingHom.id ℂ) ζ x := by
  classical
  have h : IsColouredValue C ζ L (fun a => Pi.single (μ a) 1)
      (RatFunc.eval (RingHom.id ℂ) ζ x) := by
    have hne : ∀ ν : Fin m → I → ℤ,
        (∀ a, (Pi.single (μ a) 1 : (I → ℤ) → RatFunc ℂ) (ν a) ≠ 0) → ν = μ := fun ν hν =>
      funext fun a => not_not.1 fun h => hν a (Pi.single_eq_of_ne h _)
    refine ⟨hζ, fun a => isColour_single (hμ a), fun _ => x, fun ν hν => hne ν hν ▸ hx, ?_⟩
    rw [finsum_eq_single _ μ fun ν hν => ?_]
    · simp
    · obtain ⟨a, ha⟩ := not_forall.1 fun h => hν (hne ν h)
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (not_not.1 ha), zero_mul]
  exact ⟨fun hz => isColouredValue_unique hz h, fun hz => hz ▸ h⟩

/-- The unknot with the framing `f`, coloured by the module `V_1` of `sl₂`, has the value
`v ^ (3 f / 2) (v + v⁻¹)`, where `ζ` is the square root of `v`. -/
theorem isColouredValue_unknot_sl2_iff (hζ : ζ ≠ 0) (f : ℤ) :
    IsColouredValue (typeA 1) ζ ⟨Knot.unknot.toSphere, fun _ : Fin 1 => f⟩
        (fun _ => Pi.single (fun _ => 1) 1) z ↔
      z = ζ ^ (3 * f) * (ζ ^ 2 + (ζ ^ 2)⁻¹) := by
  have hmem : ∀ k : ℤ, ((ratParam ^ k : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := fun k => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing k
  have h := isColouredValue_single_iff (C := typeA 1) (z := z) hζ (fun _ _ => zero_le_one)
    (isLinkValue_unknot_typeA_one_standard_framing ratParam not_isOfFinOrder_ratFuncX f)
  have he := laurentEval_apply ζ hζ (⟨_, hmem (3 * f)⟩ * (⟨_, hmem 2⟩ + ⟨_, hmem (-2)⟩))
  rw [map_mul, map_add, _root_.WRT.Lie.laurentEval_ratParam_zpow hζ,
    _root_.WRT.Lie.laurentEval_ratParam_zpow hζ, _root_.WRT.Lie.laurentEval_ratParam_zpow hζ,
    zpow_neg] at he
  exact h.trans (Eq.congr_right he.symm)

/-- A link with a component that carries the colour `0` has the value `0`. -/
theorem IsColouredValue.eq_zero (h : IsColouredValue C ζ L κ z) {a : Fin m} (ha : κ a = 0) :
    z = 0 := by
  obtain ⟨-, -, J, -, rfl⟩ := h
  rw [finsum_eq_zero_of_forall_eq_zero fun μ => ?_, RatFunc.eval_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ a) (congrFun ha _), zero_mul]

variable {N n : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {w : List (Fin (n - 1) × Bool)}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- The colours of the components, read on the cycles of the permutation of the braid word. -/
private def onCycles (e : Fin m → ReshetikhinTuraev.Component w)
    (κ : Fin m → (I → ℤ) → RatFunc ℂ) (k : ReshetikhinTuraev.Component w) (μ : I → ℤ) : RatFunc ℂ :=
  ∑ a, if e a = k then κ a μ else 0

/-- The state sum as a multilinear function of the colours of the components. -/
private def stateSum (he : Function.Bijective e)
    (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) :
    MultilinearMap (RatFunc ℂ) (fun _ : Fin m => (I → ℤ) → RatFunc ℂ) (RatFunc ℂ) where
  toFun ψ := braidValue C ratParam ρ col c w (onCycles e ψ)
  map_update_add' := fun {inst} g k x y => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    have h := braidValue_sum_update_add_smul C ratParam ρ col c w he.1 g k 1 x y
    rw [one_smul, one_mul] at h
    exact h
  map_update_smul' := fun {inst} g k a x => by
    cases Subsingleton.elim inst (instDecidableEqFin m)
    have h := braidValue_sum_update_add_smul C ratParam ρ col c w he.1 g k a x 0
    have h0 := braidValue_sum_update_add_smul C ratParam ρ col c w he.1 g k 1 0 0
    rw [one_smul, one_mul, add_zero] at h0
    rw [add_zero, left_eq_add.1 h0, add_zero] at h
    exact h

omit [DecidableEq I] in
/-- A colour is the sum of its terms. -/
private theorem eq_sum_single {Ω : (I → ℤ) → RatFunc ℂ} (hΩ : (Function.support Ω).Finite) :
    Ω = ∑ μ ∈ hΩ.toFinset, Ω μ • Pi.single μ 1 := by
  funext ν
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset, Function.mem_support, ne_eq]
  split_ifs with hν
  · rfl
  · exact not_not.1 fun h => hν (hΩ.mem_toFinset.2 h)

/-- The state sum with one module on each component. -/
private theorem stateSum_single (he : Function.Bijective e)
    (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) (μ : Fin m → I → ℤ) :
    stateSum (ρ := ρ) (col := col) he c (fun a => Pi.single (μ a) 1) =
      braidValue C ratParam ρ col c w fun k ν => if ∃ a, e a = k ∧ μ a = ν then 1 else 0 := by
  refine congrArg (braidValue C ratParam ρ col c w) (funext fun k => funext fun ν => ?_)
  obtain ⟨a, rfl⟩ := he.2 k
  rw [onCycles, Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb (he.1 h))
    (fun h => absurd (Finset.mem_univ a) h), if_pos rfl, Pi.single_apply]
  refine if_congr ⟨fun h => ⟨a, rfl, h.symm⟩, fun ⟨b, hb, h⟩ => ?_⟩ rfl rfl
  rw [← h, he.1 hb]

/-- The state sum is the sum over the choices of one weight for each component. -/
private theorem stateSum_eq_sum (he : Function.Bijective e)
    (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ))
    (hκ : ∀ a, (Function.support (κ a)).Finite) :
    stateSum (ρ := ρ) (col := col) he c κ =
      ∑ μ ∈ Fintype.piFinset fun a => (hκ a).toFinset, (∏ a, κ a (μ a)) *
        braidValue C ratParam ρ col c w fun k ν => if ∃ a, e a = k ∧ μ a = ν then 1 else 0 := by
  conv_lhs => rw [funext fun a => eq_sum_single (hκ a), MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MultilinearMap.map_smul_univ, stateSum_single]
  rfl

/-- **The value on a closed braid.**  When the framed link is the closure of a braid word, its value
is the state sum of the word in any sum of highest weight modules that contains the modules of the
colours. -/
theorem isColouredValue_iff_colouredValue (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hw : Braid.IsFramedClosure w L e) (hζ : ζ ≠ 0)
    (hκ : ∀ a, IsColour C (κ a)) (hcol : ∀ a, Function.support (κ a) ⊆ Set.range col) :
    IsColouredValue C ζ L κ z ↔ z = colouredValue C ζ ρ col w₀ w e κ := by
  have hJ : IsColouredValue C ζ L κ (colouredValue C ζ ρ col w₀ w e κ) := by
    refine ⟨hζ, hκ, _, fun μ hμ => ⟨not_isOfFinOrder_ratFuncX, n, w, e, hw, N, ρ, col, hρ,
      fun a => hcol a (hμ a), w₀, hw₀, rfl⟩, ?_⟩
    refine congrArg (RatFunc.eval (RingHom.id ℂ) ζ)
      ((stateSum_eq_sum hw.bijective (braiding C ratParam ρ ρ w₀) fun a => (hκ a).1).trans
        (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro a
    rw [Set.Finite.mem_toFinset]
    exact fun h => hμ (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ a) h) _)
  exact ⟨fun h => isColouredValue_unique h hJ, fun h => h ▸ hJ⟩

/-- The rational functions without a pole at `ζ`. -/
private def regular (ζ : ℂ) : Subsemiring (RatFunc ℂ) where
  carrier := {x | Polynomial.eval₂ (RingHom.id ℂ) ζ x.denom ≠ 0}
  mul_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ ζ (RatFunc.denom_mul_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  one_mem' := by simp
  add_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ ζ (RatFunc.denom_add_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  zero_mem' := by simp

/-- The value at `ζ` of a sum of products of rational functions without a pole there. -/
private theorem eval_sum_mul {α : Type*} (S : Finset α) {x y : α → RatFunc ℂ}
    (hx : ∀ i ∈ S, x i ∈ regular ζ) (hy : ∀ i ∈ S, y i ∈ regular ζ) :
    RatFunc.eval (RingHom.id ℂ) ζ (∑ i ∈ S, x i * y i) =
      ∑ i ∈ S, RatFunc.eval (RingHom.id ℂ) ζ (x i) * RatFunc.eval (RingHom.id ℂ) ζ (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h := fun k hk => Finset.mem_insert_of_mem (a := k) (b := i) (s := S) hk
    have hi' := Finset.mem_insert_self i S
    have hS : ∑ k ∈ S, x k * y k ∈ regular ζ :=
      sum_mem fun k hk => mul_mem (hx k (h k hk)) (hy k (h k hk))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih (fun k hk => hx k (h k hk)) fun k hk =>
      hy k (h k hk), ← RatFunc.eval_mul _ _ (hx i hi') (hy i hi')]
    exact RatFunc.eval_add _ _ (mul_mem (hx i hi') (hy i hi')) hS

/-- The state sum of colours has no pole at a number that is not zero. -/
private theorem stateSum_mem_regular (he : Function.Bijective e) (hζ : ζ ≠ 0)
    (hρ : IsHighestWeightSum C ratParam ρ col) (hw₀ : C.IsLongestWord w₀)
    (hκ : ∀ a, IsColour C (κ a)) :
    stateSum (ρ := ρ) (col := col) he (braiding C ratParam ρ ρ w₀) κ ∈ regular ζ := by
  rw [stateSum_eq_sum he _ fun a => (hκ a).1]
  refine sum_mem fun μ _ => mul_mem (prod_mem fun a _ => regular_of_mem_coeffRing hζ ((hκ a).2.2 _)) ?_
  exact eval₂_denom_ne_zero_of_mem_laurentRing (braidValue_mem_laurentRing hρ hw₀ w _ fun k ν => by
    split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]) hζ

/-- If two state sums agree at `ζ` when the component `j` carries `Ω` and the others carry single
modules, then they agree when the others carry combinations of these modules. -/
private theorem eval_stateSum_eq {n' m' : ℕ} {w' : List (Fin (n' - 1) × Bool)}
    {e' : Fin m' → ReshetikhinTuraev.Component w'} (he : Function.Bijective e)
    (he' : Function.Bijective e') (hζ : ζ ≠ 0) (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hκ : ∀ a, IsColour C (κ a)) (f : Fin m ≃ Fin m') (j : Fin m)
    (h : ∀ μ : Fin m → I → ℤ, (∀ a, a ≠ j → κ a (μ a) ≠ 0) →
      colouredValue C ζ ρ col w₀ w e (fun a => if a = j then κ j else Pi.single (μ a) 1) =
        colouredValue C ζ ρ col w₀ w' e'
          (fun b => if f.symm b = j then κ j else Pi.single (μ (f.symm b)) 1)) :
    colouredValue C ζ ρ col w₀ w e κ = colouredValue C ζ ρ col w₀ w' e' (κ ∘ f.symm) := by
  let S : Fin m → Finset (I → ℤ) := fun a => if a = j then {0} else (hκ a).1.toFinset
  let x : (Fin m → I → ℤ) → Fin m → RatFunc ℂ := fun μ a => if a = j then 1 else κ a (μ a)
  let ψ : (Fin m → I → ℤ) → Fin m → (I → ℤ) → RatFunc ℂ := fun μ a =>
    if a = j then κ j else Pi.single (μ a) 1
  have hexp : ∀ M : MultilinearMap (RatFunc ℂ) (fun _ : Fin m => (I → ℤ) → RatFunc ℂ) (RatFunc ℂ),
      M κ = ∑ μ ∈ Fintype.piFinset S, (∏ a, x μ a) * M (ψ μ) := fun M => by
    have h1 : κ = fun a => ∑ μ ∈ S a, (if a = j then κ j else κ a μ • Pi.single μ 1) := by
      funext a
      by_cases ha : a = j
      · simp [S, ha]
      · simp only [S, if_neg ha]
        exact eq_sum_single (hκ a).1
    conv_lhs => rw [h1, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_eq_mul, ← MultilinearMap.map_smul_univ]
    refine congrArg M (funext fun a => ?_)
    by_cases ha : a = j <;> simp [x, ψ, ha]
  have hμ : ∀ μ ∈ Fintype.piFinset S, ∀ a, a ≠ j → κ a (μ a) ≠ 0 := fun μ hμ a ha => by
    have h1 := Fintype.mem_piFinset.1 hμ a
    rw [show S a = (hκ a).1.toFinset from if_neg ha] at h1
    exact (hκ a).1.mem_toFinset.1 h1
  have hψ : ∀ μ ∈ Fintype.piFinset S, ∀ a, IsColour C (ψ μ a) := fun μ hμS a => by
    by_cases ha : a = j
    · simp only [ψ, if_pos ha]
      exact hκ j
    · simp only [ψ, if_neg ha]
      exact isColour_single ((hκ a).2.1 _ (hμ μ hμS a ha))
  have hA := hexp (stateSum (ρ := ρ) (col := col) he (braiding C ratParam ρ ρ w₀))
  have hB := hexp ((stateSum (ρ := ρ) (col := col) he' (braiding C ratParam ρ ρ w₀)).domDomCongr
    f.symm)
  have hx : ∀ μ ∈ Fintype.piFinset S, (∏ a, x μ a) ∈ regular ζ := fun μ _ =>
    prod_mem fun a _ => by
      by_cases ha : a = j
      · simp only [x, if_pos ha]
        exact one_mem _
      · simp only [x, if_neg ha]
        exact regular_of_mem_coeffRing hζ ((hκ a).2.2 _)
  change RatFunc.eval (RingHom.id ℂ) ζ (stateSum (ρ := ρ) (col := col) he _ κ) =
    RatFunc.eval (RingHom.id ℂ) ζ (((stateSum (ρ := ρ) (col := col) he' _).domDomCongr f.symm) κ)
  rw [hA, hB]
  refine (eval_sum_mul _ hx fun μ hμS => stateSum_mem_regular he hζ hρ hw₀ (hψ μ hμS)).trans
    (Eq.trans (Finset.sum_congr rfl fun μ hμS => congrArg _ (h μ (hμ μ hμS)))
      (eval_sum_mul _ hx fun μ hμS => stateSum_mem_regular he' hζ hρ hw₀ fun b =>
        hψ μ hμS (f.symm b)).symm)

end Value

section Colours

variable {Ω : (I → ℤ) → RatFunc ℂ}

/-- A sum of highest weight modules that contains the modules of finitely many colours. -/
private theorem exists_module (hC : C.IsFiniteType) {m : ℕ} {κ : Fin m → (I → ℤ) → RatFunc ℂ}
    (hκ : ∀ a, IsColour C (κ a)) :
    ∃ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
      (col : Fin N → I → ℤ) (w₀ : List I),
      IsHighestWeightSum C ratParam ρ col ∧ C.IsLongestWord w₀ ∧
        ∀ a, Function.support (κ a) ⊆ Set.range col := by
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C ratParam hC
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX)
    (Finset.univ.biUnion fun a => (hκ a).1.toFinset) fun μ hμ => by
      obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hμ
      exact (hκ a).2.1 μ ((hκ a).1.mem_toFinset.1 ha)
  exact ⟨N, ρ, col, w₀, hρ, hw₀, fun a μ hμ => (hcol μ).1
    (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, (hκ a).1.mem_toFinset.2 hμ⟩)⟩

/-- **Linearity.**  The value is linear in the colour of each component: a coefficient `p` in
`ℂ[v, v⁻¹]` comes out with its value at `ζ`. -/
theorem IsColouredValue.update_smul_add {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {κ : Fin m → (I → ℤ) → RatFunc ℂ} {z z' : ℂ} (hC : C.IsFiniteType) {a : Fin m}
    {Ω Ω' : (I → ℤ) → RatFunc ℂ} {p : RatFunc ℂ}
    (hp : p ∈ _root_.WRT.Lie.IsStrongKirbyColor.coeffRing C)
    (h : IsColouredValue C ζ L (Function.update κ a Ω) z)
    (h' : IsColouredValue C ζ L (Function.update κ a Ω') z') :
    IsColouredValue C ζ L (Function.update κ a (p • Ω + Ω'))
      (RatFunc.eval (RingHom.id ℂ) ζ p * z + z') := by
  obtain ⟨hΩ, hκ⟩ := (Function.forall_update_iff κ fun _ ψ => IsColour C ψ).1 h.2.1
  have hΩ' := ((Function.forall_update_iff κ fun _ ψ => IsColour C ψ).1 h'.2.1).1
  have hsup : Function.support (p • Ω + Ω') ⊆ Function.support Ω ∪ Function.support Ω' :=
    (Function.support_add _ _).trans
      (Set.union_subset_union_left _ (Function.support_const_smul_subset p Ω))
  have hsum : IsColour C (p • Ω + Ω') :=
    ⟨(hΩ.1.union hΩ'.1).subset hsup, fun μ hμ => (hsup hμ).elim (hΩ.2.1 μ) (hΩ'.2.1 μ), fun μ =>
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ hp (hΩ.2.2 μ)) (hΩ'.2.2 μ)⟩
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module hC
    (κ := Fin.cons Ω' (Function.update κ a Ω)) (Fin.cases hΩ' h.2.1)
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨hcolΩ, hcolκ⟩ := (Function.forall_update_iff κ fun _ ψ => Function.support ψ ⊆
    Set.range col).1 fun b => hcol b.succ
  have hcolour : ∀ {Ψ : (I → ℤ) → RatFunc ℂ}, IsColour C Ψ → ∀ b,
      IsColour C (Function.update κ a Ψ b) := fun hΨ =>
    (Function.forall_update_iff κ fun _ ψ => IsColour C ψ).2 ⟨hΨ, hκ⟩
  have hrange : ∀ {Ψ : (I → ℤ) → RatFunc ℂ}, Function.support Ψ ⊆ Set.range col → ∀ b,
      Function.support (Function.update κ a Ψ b) ⊆ Set.range col := fun hΨ =>
    (Function.forall_update_iff κ fun _ ψ => Function.support ψ ⊆ Set.range col).2 ⟨hΨ, hcolκ⟩
  have hζ := h.1
  have hreg : ∀ {Ψ : (I → ℤ) → RatFunc ℂ}, IsColour C Ψ →
      stateSum (ρ := ρ) (col := col) hw.bijective (braiding C ratParam ρ ρ w₀)
        (Function.update κ a Ψ) ∈ regular ζ := fun hΨ =>
    stateSum_mem_regular hw.bijective hζ hρ hw₀ (hcolour hΨ)
  have hp' : p ∈ regular ζ := regular_of_mem_coeffRing hζ hp
  rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ (hcolour hΩ) (hrange hcolΩ)] at h
  rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ (hcolour hΩ') (hrange (hcol 0))] at h'
  rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ (hcolour hsum)
    (hrange (hsup.trans (Set.union_subset hcolΩ (hcol 0)))), h, h']
  change _ = RatFunc.eval (RingHom.id ℂ) ζ (stateSum (ρ := ρ) (col := col) hw.bijective _ _)
  rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul, smul_eq_mul,
    RatFunc.eval_add _ _ (mul_mem hp' (hreg hΩ)) (hreg hΩ'), RatFunc.eval_mul _ _ hp' (hreg hΩ)]
  rfl

/-- The value with the same colour on all components. -/
private theorem value_eq_colouredValue {N n m : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → I → ℤ} {w₀ : List I} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Function.Bijective e) :
    _root_.WRT.Lie.IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w =
      colouredValue C ζ ρ col w₀ w e fun _ => Ω := by
  refine congrArg (fun ω => RatFunc.eval (RingHom.id ℂ) ζ
    (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w ω))
    (funext fun k => funext fun μ => ?_)
  obtain ⟨a, rfl⟩ := he.2 k
  rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb (he.1 h))
    (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]

private theorem ne_zero_of_isOfFinOrder (hζ : IsOfFinOrder ζ) : ζ ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
  rw [zero_pow hk.ne'] at h1
  exact zero_ne_one h1

/-- **The strong Kirby colours.**  A strong Kirby colour in the sense of the library is a Kirby
colour that is a strong handle-slide colour. -/
theorem isStrongKirbyColor_iff :
    _root_.WRT.Lie.IsStrongKirbyColor C ζ Ω ↔
      IsKirbyColour C ζ Ω ∧ IsStrongHandleSlideColour C ζ Ω := by
  constructor
  · rintro ⟨hC, hζ, hΩ, h⟩
    have hζ0 : ζ ≠ 0 := ne_zero_of_isOfFinOrder hζ
    have hΩ' : IsColour C Ω := hΩ
    have hslide : IsHandleSlideColour C ζ Ω := by
      refine ⟨hC, hζ, hΩ, fun m n L L' z z' hLL' hz hz' => ?_⟩
      obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module hC.1 (fun _ : Fin 1 => hΩ')
      obtain ⟨k, w, e, hw⟩ := L.exists_isFramedClosure
      obtain ⟨k', w', e', hw'⟩ := L'.exists_isFramedClosure
      rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ0 (fun _ => hΩ) fun _ => hcol 0,
        ← value_eq_colouredValue hw.bijective] at hz
      rw [isColouredValue_iff_colouredValue hρ hw₀ hw' hζ0 (fun _ => hΩ) fun _ => hcol 0,
        ← value_eq_colouredValue hw'.bijective] at hz'
      obtain ⟨h1, h2, -⟩ := (h N ρ col w₀ hρ hw₀ (hcol 0)).2.2 k k' m n w w' L L' e e' hw hw'
      rw [hz, hz']
      exact hLL'.elim h1 h2
    refine ⟨⟨hslide, fun ε hz => ?_⟩, hslide, fun m n L L' e i j κ z z' hs hcod hj hκ hz hz' => ?_⟩
    · obtain ⟨b, hb⟩ : ∃ b : Bool, (ε : ℤ) = if b then 1 else -1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
      obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module hC.1 (fun _ : Fin 1 => hΩ')
      have hw := Braid.isFramedClosure_singleton_unknot b
      rw [hb, isColouredValue_iff_colouredValue hρ hw₀ hw hζ0 (fun _ => hΩ) fun _ => hcol 0,
        ← value_eq_colouredValue hw.bijective] at hz
      obtain ⟨h1, h2, -⟩ := h N ρ col w₀ hρ hw₀ (hcol 0)
      cases b
      exacts [h2 hz.symm, h1 hz.symm]
    · subst hj
      have hκc := hz.2.1
      obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module hC.1 hκc
      obtain ⟨k, w, c, hw⟩ := L.exists_isFramedClosure
      obtain ⟨k', w', c', hw'⟩ := L'.exists_isFramedClosure
      rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ0 hκc hcol] at hz
      have hz2 := (isColouredValue_iff_colouredValue (κ := κ ∘ e.symm) hρ hw₀ hw' hζ0
        (fun b => hκc _) fun b => hcol _).1 hz'
      rw [hz, hz2]
      refine eval_stateSum_eq hw.bijective hw'.bijective hζ0 hρ hw₀ hκc e j fun μ hμ => ?_
      have hβ : ∀ a, ∃ β, a ≠ j → C.toWeight β = μ a := fun a => by
        by_cases ha : a = j
        · exact ⟨0, fun h => absurd ha h⟩
        · obtain ⟨β, hβ⟩ := hκ a ha (hμ a ha)
          exact ⟨β, fun _ => hβ⟩
      choose β hβ using hβ
      have h3 := ((h N ρ col w₀ hρ hw₀ (hcol j)).2.2 k k' m n w w' L L' c c' hw hw').2.2 e i j β hs
        hcod fun a ha => by
          rw [hβ a ha]
          exact hcol a (hμ a ha)
      have hfun : ∀ a, (if a = j then κ j else Pi.single (μ a) 1 : (I → ℤ) → RatFunc ℂ) =
          if a = j then κ j else Pi.single (C.toWeight (β a)) 1 := fun a => by
        by_cases ha : a = j
        · rw [if_pos ha, if_pos ha]
        · rw [if_neg ha, if_neg ha, hβ a ha]
      simp only [hfun]
      exact h3
  · rintro ⟨⟨⟨hC, hζ, hΩ, h⟩, hU⟩, -, hstrong⟩
    have hζ0 : ζ ≠ 0 := ne_zero_of_isOfFinOrder hζ
    refine ⟨hC, hζ, hΩ, fun N ρ col w₀ hρ hw₀ hcol => ?_⟩
    have hval : ∀ {k m : ℕ} {w : List (Fin (k - 1) × Bool)}
        {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
        {c : Fin m → ReshetikhinTuraev.Component w}, Braid.IsFramedClosure w L c →
        IsColouredValue C ζ L (fun _ => Ω)
          (_root_.WRT.Lie.IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) Ω w) :=
      fun hw => (isColouredValue_iff_colouredValue hρ hw₀ hw hζ0 (fun _ => hΩ) fun _ => hcol).2
        (value_eq_colouredValue hw.bijective)
    refine ⟨fun h0 => hU 1 ?_, fun h0 => hU (-1) ?_, fun k k' m n w w' L L' c c' hw hw' =>
      ⟨fun hL => h m n L L' _ _ (Or.inl hL) (hval hw) (hval hw'),
        fun hL => h m n L L' _ _ (Or.inr hL) (hval hw) (hval hw'), fun e i j β hs hcod hβ => ?_⟩⟩
    · exact h0 ▸ hval (Braid.isFramedClosure_singleton_unknot true)
    · exact h0 ▸ hval (Braid.isFramedClosure_singleton_unknot false)
    · have hcols : ∀ a, IsColour C (if a = j then Ω else Pi.single (C.toWeight (β a)) 1) ∧
          Function.support (if a = j then Ω else Pi.single (C.toWeight (β a)) 1) ⊆
            Set.range col := fun a => by
        by_cases ha : a = j
        · rw [if_pos ha]
          exact ⟨hΩ, hcol⟩
        · rw [if_neg ha]
          obtain ⟨b, hb⟩ := hβ a ha
          refine ⟨isColour_single fun i => ?_, Pi.support_single_subset.trans ?_⟩
          · rw [← hb]
            exact hρ.nonneg (pow_index_pow_ne_one C ratParam hC.1 not_isOfFinOrder_ratFuncX) b i
          · rintro _ rfl
            exact ⟨b, hb⟩
      refine hstrong m n L L' e i j
        (fun a => if a = j then Ω else Pi.single (C.toWeight (β a)) 1) _ _ hs hcod (if_pos rfl)
        (fun a ha => ?_) ((isColouredValue_iff_colouredValue hρ hw₀ hw hζ0 (fun a => (hcols a).1)
          fun a => (hcols a).2).2 rfl)
        ((isColouredValue_iff_colouredValue hρ hw₀ hw' hζ0 (fun b => (hcols _).1)
          fun b => (hcols _).2).2 rfl)
      rw [if_neg ha]
      refine Pi.support_single_subset.trans ?_
      rintro _ rfl
      exact ⟨β a, rfl⟩

/-- The trivial module gives every framed link the value `1`. -/
theorem isColouredValue_trivial_iff {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {z : ℂ}
    (hC : C.IsFiniteType) (hζ : ζ ≠ 0) :
    IsColouredValue C ζ L (fun _ => Pi.single 0 1) z ↔ z = 1 := by
  have h0 : IsColour C (Pi.single 0 1) := isColour_single fun _ => le_rfl
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module hC fun _ : Fin 1 => h0
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  rw [isColouredValue_iff_colouredValue hρ hw₀ hw hζ (fun _ => h0) fun _ => hcol 0,
    ← value_eq_colouredValue hw.bijective,
    _root_.WRT.Lie.value_single_zero ζ hρ hw₀ (hcol 0 (by simp)) w]

/-- The trivial module is a Kirby colour at every root of unity. -/
theorem isKirbyColour_trivial (hC : C.IsSimple) (hζ : IsOfFinOrder ζ) :
    IsKirbyColour C ζ (Pi.single 0 1) := by
  have h := fun {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {z : ℂ} =>
      isColouredValue_trivial_iff (L := L) (z := z) hC.1 (ne_zero_of_isOfFinOrder hζ)
  exact ⟨⟨hC, hζ, isColour_single fun _ => le_rfl, fun m n L L' z z' _ hz hz' =>
    (h.1 hz).trans (h.1 hz').symm⟩, fun ε h0 => zero_ne_one (h.1 h0)⟩

/-- At `ζ = 1` the trivial module is also a strong handle-slide colour. -/
theorem isStrongHandleSlideColour_trivial_one (hC : C.IsSimple) :
    IsStrongHandleSlideColour C 1 (Pi.single 0 1) :=
  (isStrongKirbyColor_iff.1 (_root_.WRT.Lie.isStrongKirbyColor_trivial_one hC)).2

/-- At some root of unity the trivial module of `sl₂`, a Kirby colour, is not a strong handle-slide
colour: it does not see that a handle slide over it changes the framing of a component with
`V_2`. -/
theorem exists_not_isStrongHandleSlideColour_trivial :
    ∃ ζ : ℂ, IsKirbyColour (typeA 1) ζ (Pi.single 0 1) ∧
      ¬ IsStrongHandleSlideColour (typeA 1) ζ (Pi.single 0 1) := by
  obtain ⟨ζ, hζ, -, h⟩ := _root_.WRT.Lie.exists_value_eq_one_and_not_isStrongKirbyColor_trivial
  have hK := isKirbyColour_trivial isSimple_typeA_one hζ
  exact ⟨ζ, hK, fun hs => h (isStrongKirbyColor_iff.2 ⟨hK, hs⟩)⟩

/-- The colour `0` is a strong handle-slide colour. -/
theorem isStrongHandleSlideColour_zero (hC : C.IsSimple) (hζ : IsOfFinOrder ζ) :
    IsStrongHandleSlideColour C ζ 0 := by
  refine ⟨⟨hC, hζ, ⟨by simp, by simp, fun μ => Subalgebra.zero_mem _⟩,
    fun m n L L' z z' h hz hz' => ?_⟩, fun m n L L' e i j κ z z' _ _ hj _ hz hz' => ?_⟩
  · obtain rfl : m = n := h.elim (fun ⟨g, _⟩ => (Fin.equiv_iff_eq.1 ⟨g⟩).symm) fun ⟨g, _⟩ =>
      Fin.equiv_iff_eq.1 ⟨g⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [Subsingleton.elim (fun _ : Fin 0 => (0 : (I → ℤ) → RatFunc ℂ)) fun _ => Pi.single 0 1,
        isColouredValue_trivial_iff hC.1 (ne_zero_of_isOfFinOrder hζ)] at hz hz'
      rw [hz, hz']
    · rw [hz.eq_zero (a := ⟨0, hm⟩) rfl, hz'.eq_zero (a := ⟨0, hm⟩) rfl]
  · rw [hz.eq_zero hj, hz'.eq_zero (a := e j) (by simpa using hj)]

/-- The colour `0` is not a Kirby colour. -/
theorem not_isKirbyColour_zero : ¬ IsKirbyColour C ζ 0 := fun h => by
  obtain ⟨z, hz⟩ := exists_isColouredValue (L := ⟨Knot.unknot.toSphere, fun _ : Fin 1 => 1⟩)
    h.1.1.1 (ne_zero_of_isOfFinOrder h.1.2.1) fun _ => h.1.2.2.1
  exact h.2 1 (hz.eq_zero (a := 0) rfl ▸ hz)

/-- At `ζ = -1`, where `v = 1`, a framed link with all components coloured by the module `V_1` of
`sl₂` has the value `∏ 2 (-1) ^ f`, over the framings `f` of the components. -/
theorem isColouredValue_sl2_neg_one_iff {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {z : ℂ} :
    IsColouredValue (typeA 1) (-1) L (fun _ => Pi.single (fun _ => 1) 1) z ↔
      z = ∏ a, 2 * (-1) ^ L.framing a := by
  have h1 : IsColour (typeA 1) (Pi.single (fun _ => 1) 1) := isColour_single fun _ => zero_le_one
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hcol⟩ := exists_module isSimple_typeA_one.1 fun _ : Fin 1 => h1
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  rw [isColouredValue_iff_colouredValue hρ hw₀ hw (neg_ne_zero.2 one_ne_zero) (fun _ => h1)
    fun _ => hcol 0]
  refine Eq.congr_right ((hρ.eval_neg_one_braidValue_sl2_of_bijective hw₀ w hw.bijective _
    fun a μ => ?_).trans (Finset.prod_congr rfl fun a _ => ?_))
  · rw [Pi.single_apply]
    split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  · obtain ⟨b, hb⟩ := hcol 0 (show (fun _ => 1 : Fin 1 → ℤ) ∈ _ by simp)
    have hcard : Fintype.card {b // col b = fun _ => 1} = 2 := by
      have h2 := hρ.card_sl2 not_isOfFinOrder_ratFuncX b
      rwa [hb] at h2
    have hf : ReshetikhinTuraev.linkingMatrix w (e a) (e a) = L.framing a := by
      have h2 := hw.linkingMatrix_apply a a
      rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at h2
      exact h2.symm
    calc _ = ∑ b, if col b = fun _ => 1 then (-1 : ℂ) ^ L.framing a else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : col b = fun _ => 1
          · rw [if_pos hb, hb, Pi.single_eq_same, RatFunc.eval_one, if_pos odd_one, one_mul, hf]
          · rw [if_neg hb, Pi.single_eq_of_ne hb, RatFunc.eval_zero, zero_mul]
      _ = 2 * (-1) ^ L.framing a := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hcard,
            Nat.cast_ofNat]

/-- The module `V_1` of `sl₂` is a colour, but not a handle-slide colour at `ζ = -1`: a handle slide
can change the parity of a framing. -/
theorem not_isHandleSlideColour_sl2_neg_one :
    ¬ IsHandleSlideColour (typeA 1) (-1) (Pi.single (fun _ => 1) 1) := fun h => by
  have h1 := h.2.2.2 _ _ _ _ _ _ (Or.inr (Kirby.isHandleSlide_hopfSlide 0 1))
    (isColouredValue_sl2_neg_one_iff.2 rfl) (isColouredValue_sl2_neg_one_iff.2 rfl)
  norm_num [Fin.prod_univ_two] at h1

end Colours

end

end Lie

end WRT

end Published3
