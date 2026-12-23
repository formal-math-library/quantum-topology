/-
Tests for the algorithm along the order of the monomials.
-/
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumAffine.AlgorithmMonomialOrder
import Canon.Lemmas.QuantumAffine.StringExpansion
import Canon.Lemmas.QuantumAffine.WeightOrder
import Canon.QuantumGroup.QuantumAffineAlgorithm.Sanity
import Canon.QuantumGroup.QuantumAffineMonomialOrder

/-!
# Tests for the runs along the order of the monomials

* Every run along an order of the weights is one along the order of the monomials.
* At the start exactly the first monomial may be expanded; with `Y_a` and `Y_{a q²}⁻¹` present the
  second waits for the first.
* The order is that of quotients: `Y_a⁻¹` need not wait for `Y_a` when `q² ≠ 1`, though its weight
  is lower, and no order of the weights lets it go first.
* A quotient by factors `A` at two nodes makes a monomial wait, as one factor does.
* The runs go downwards: nothing above an expanded monomial is left, also none that came later.
* All finished runs agree, and agree with the finished runs along any total order of the weights,
  so the algorithm of the source has the same output.
* From `Y_b Y_{b q²}` the middle monomial goes before the lowest, in every run.
* In no steps only the start is reached; a step expands a monomial once, and for quantum affine `sl(2)` a run from `Y_a` ends after two.
-/

namespace QuantumGroup

namespace QuantumAffineMonomialOrderSanity

open QuantumGroup.QuantumAffine
open _root_.QuantumAffine (monomialWeight monomialWeight_single)

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The rule of the source is given back: along a total order of the weights, read on monomials
through their weights, exactly the monomials of `CanExpand` may be expanded next. -/
theorem canExpandAlong_weight_iff {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (S : _root_.QuantumAffine.Algorithm.State I) (m : I × ℂˣ →₀ ℤ) :
    CanExpandAlong (fun n n' => r (monomialWeight n) (monomialWeight n')) S m ↔
      CanExpand C r S m :=
  ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

/-- The algorithm of the source is given back: along a total order of the weights the states
reached are those of `AlgorithmReaches`, with the same numbers of steps. -/
theorem reachesAlong_weight_iff {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (top : I × ℂˣ →₀ ℤ) (S : _root_.QuantumAffine.Algorithm.State I) (k : ℕ) :
    ReachesAlong C q (fun n n' => r (monomialWeight n) (monomialWeight n')) top S k ↔
      AlgorithmReaches C q r top S k := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hm hE ih => exact ih.step ((canExpandAlong_weight_iff C hr _ _).1 hm) hE
  · intro h
    induction h with
    | start => exact .start
    | step _ hm hE ih => exact ih.step ((canExpandAlong_weight_iff C hr _ _).2 hm) hE

/-- For a Cartan matrix of finite type and `q` no root of unity the order of monomials is a strict
partial order, and it refines the partial order of their weights. -/
theorem isAProductBelow_strict (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    IsStrictOrder (I × ℂˣ →₀ ℤ) (IsAProductBelow C q) ∧
      ∀ n m, IsAProductBelow C q n m → MonomialBelow C n m :=
  ⟨isStrictOrder_isAProductBelow hC hq, fun _ _ ⟨hne, β, hβ⟩ =>
    monomialBelow_of_aProduct (q := q) hC (β := β)
      (fun h0 => hne (by simpa [h0, aProduct] using hβ)) hβ⟩

/-- For `sl(2)` the monomial `Y_{a q²}⁻¹ = Y_a A_{a q}⁻¹` is lower than `Y_a`, and not conversely. -/
theorem isAProductBelow_slTwo (a : ℂˣ) :
    IsAProductBelow (CartanDatum.typeA 1) q (Finsupp.single (0, a * q ^ 2) (-1))
        (Finsupp.single (0, a) 1) ∧
      ¬ IsAProductBelow (CartanDatum.typeA 1) q (Finsupp.single (0, a) 1)
        (Finsupp.single (0, a * q ^ 2) (-1)) := by
  refine ⟨⟨fun e => ?_, Finsupp.single (0, a * q) 1, ?_⟩, fun ⟨_, β, hβ⟩ => ?_⟩
  · have := congrFun (congrArg monomialWeight e) 0
    simp [monomialWeight_single] at this
  · rw [aProduct, Finsupp.sum_single_index (by simp), one_smul,
      QuantumAffineQCharacterSanity.aExponent_slTwo, mul_inv_cancel_right, mul_assoc, ← pow_two,
      Finsupp.single_neg]
    abel
  · have hw := congrFun (congrArg monomialWeight hβ) 0
    rw [map_add, monomialWeight_aProduct] at hw
    simp [monomialWeight_single, Matrix.mulVec, dotProduct, CartanDatum.typeA,
      CartanDatum.ofSymm, CartanMatrix.A] at hw
    omega

/-- What an order of the weights allows next the order of the monomials allows. -/
theorem canExpandAlong_of_canExpand (hC : C.IsFiniteType)
    {r : (I → ℤ) → (I → ℤ) → Prop} {S : _root_.QuantumAffine.Algorithm.State I}
    {m : I × ℂˣ →₀ ℤ} (h : CanExpand C r S m) : CanExpandAlong (IsAProductBelow C q) S m := by
  refine ⟨h.2.1, h.2.2.1, fun m' ⟨hne, β, hβ⟩ hs => h.2.2.2 m' (h.1.2 _ _ ?_) hs⟩
  exact monomialBelow_of_aProduct (q := q) hC (β := β)
    (fun h0 => hne (by simpa [h0, aProduct] using hβ)) hβ

/-- Every run along an order of the weights is a run along the order of the monomials. -/
theorem reachesAlong_of_algorithmReaches (hC : C.IsFiniteType)
    {r : (I → ℤ) → (I → ℤ) → Prop} {top : I × ℂˣ →₀ ℤ}
    {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    (h : AlgorithmReaches C q r top S k) : ReachesAlong C q (IsAProductBelow C q) top S k := by
  induction h with
  | start => exact .start
  | step _ hm hE ih => exact ih.step (canExpandAlong_of_canExpand C q hC hm) hE

/-- At the start exactly the first monomial may be expanded. -/
theorem canExpandAlong_start (top m : I × ℂˣ →₀ ℤ) :
    CanExpandAlong (IsAProductBelow C q) (_root_.QuantumAffine.Algorithm.start top) m ↔ m = top := by
  refine ⟨fun h => by_contra fun hne => h.2.1 (Finsupp.single_eq_of_ne hne), ?_⟩
  rintro rfl
  exact ⟨Finset.notMem_empty _, by simp [_root_.QuantumAffine.Algorithm.start],
    fun m' hlt hs => absurd (Finsupp.single_eq_of_ne (Ne.symm hlt.1)) hs⟩

/-- With exactly `Y_a` and `Y_{a q²}⁻¹ = Y_a A_{a q}⁻¹` present and none expanded, the first may
go and the second waits. -/
theorem canExpandAlong_pair (a : ℂˣ) (S : _root_.QuantumAffine.Algorithm.State (Fin 1))
    (hd : S.done = ∅)
    (hs : ∀ n, S.s n ≠ 0 ↔ n = Finsupp.single (0, a) 1 ∨
      n = Finsupp.single (0, a * q ^ 2) (-1)) :
    CanExpandAlong (IsAProductBelow (CartanDatum.typeA 1) q) S (Finsupp.single (0, a) 1) ∧
      ¬ CanExpandAlong (IsAProductBelow (CartanDatum.typeA 1) q) S
        (Finsupp.single (0, a * q ^ 2) (-1)) := by
  classical
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a * q ^ 2) (-1) with hlow
  have hne : low ≠ top := fun e => by
    have := congrFun (congrArg monomialWeight e) 0
    simp [htop, hlow, monomialWeight_single] at this
  refine ⟨⟨by simp [hd], (hs _).2 (Or.inl rfl), fun m' ⟨hne', β, hβ⟩ hs' => ?_⟩, fun h => ?_⟩
  · obtain rfl | rfl := (hs _).1 hs'
    · exact absurd rfl hne'
    · exfalso
      have hw := congrFun (congrArg monomialWeight hβ) 0
      rw [map_add, monomialWeight_aProduct] at hw
      simp [htop, hlow, monomialWeight_single, Matrix.mulVec, dotProduct, CartanDatum.typeA,
        CartanDatum.ofSymm, CartanMatrix.A] at hw
      omega
  · have hlt : low + aProduct (CartanDatum.typeA 1) q (Finsupp.single (0, a * q) 1) = top := by
      rw [aProduct, Finsupp.sum_single_index (by simp), one_smul,
        QuantumAffineQCharacterSanity.aExponent_slTwo, mul_inv_cancel_right, mul_assoc, ← pow_two,
        htop, hlow, Finsupp.single_neg]
      abel
    simpa [hd] using h.2.2 top ⟨hne, _, hlt⟩ ((hs _).2 (Or.inl rfl))

/-- The weight of `Y_a⁻¹` is lower than that of `Y_a`, and for `q² ≠ 1` it need not wait for it:
the quotient `Y_a²` is no product of the `A`.  No order of the weights lets it go first. -/
theorem canExpandAlong_not_weight (a : ℂˣ) (hq : q * q ≠ 1)
    (S : _root_.QuantumAffine.Algorithm.State (Fin 1)) (hd : S.done = ∅)
    (hs : ∀ n, S.s n ≠ 0 ↔ n = Finsupp.single (0, a) 1 ∨ n = Finsupp.single (0, a) (-1)) :
    CanExpandAlong (IsAProductBelow (CartanDatum.typeA 1) q) S (Finsupp.single (0, a) (-1)) ∧
      ∀ r : (Fin 1 → ℤ) → (Fin 1 → ℤ) → Prop,
        ¬ CanExpand (CartanDatum.typeA 1) r S (Finsupp.single (0, a) (-1)) := by
  classical
  set top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) 1 with htop
  set low : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, a) (-1) with hlow
  refine ⟨⟨by simp [hd], (hs _).2 (Or.inr rfl), fun m' ⟨hne', β, hβ⟩ hs' => ?_⟩, fun r h => ?_⟩
  · obtain hm | hm := (hs _).1 hs'
    swap; · exact absurd hm.symm hne'
    subst hm
    exfalso
    have hw : (β.mapDomain Prod.fst) (0 : Fin 1) = 1 := by
      have := congrFun (congrArg monomialWeight hβ) 0
      rw [map_add, monomialWeight_aProduct] at this
      simp [htop, hlow, monomialWeight_single, Matrix.mulVec, dotProduct, CartanDatum.typeA,
        CartanDatum.ofSymm, CartanMatrix.A] at this
      omega
    obtain ⟨x, hx⟩ : ∃ x, β x ≠ 0 := by
      by_contra h0
      push Not at h0
      simp [show β = 0 from Finsupp.ext h0] at hw
    have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hx)
    obtain ⟨γ, rfl⟩ := le_iff_exists_add.1 hle
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
      Subsingleton.elim x.1 (0 : Fin 1), Finsupp.single_eq_same] at hw
    have hγ : γ = 0 := Finsupp.ext fun y => by
      by_contra hy
      have h2 : Finsupp.single y 1 ≤ γ := Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hy)
      obtain ⟨δ, rfl⟩ := le_iff_exists_add.1 h2
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
        Subsingleton.elim y.1 (0 : Fin 1), Finsupp.single_eq_same] at hw
      omega
    subst hγ
    obtain ⟨i, c⟩ := x
    obtain rfl := Fin.eq_zero i
    rw [add_zero, aProduct, Finsupp.sum_single_index (by simp), one_smul,
      QuantumAffineQCharacterSanity.aExponent_slTwo] at hβ
    have hcc : c * q⁻¹ ≠ c * q := fun e =>
      hq (inv_eq_iff_mul_eq_one.1 (mul_left_cancel e))
    have e1 := DFunLike.congr_fun hβ (0, c * q)
    simp [htop, hlow, Finsupp.single_apply, hcc] at e1
    split at e1 <;> omega
  · have : MonomialBelow (CartanDatum.typeA 1) low top :=
      (QuantumAffineAlgorithmSanity.monomialBelow_examples q a a 1 0).1
    simpa [hd] using h.2.2.2 top (h.1.2 _ _ this) ((hs _).2 (Or.inl rfl))

/-- A monomial waits for each one above it by factors at two nodes, `top = low A_{i,a} A_{j,b}`. -/
theorem not_canExpandAlong_mul {i j : I} (a b : ℂˣ)
    (S : _root_.QuantumAffine.Algorithm.State I) (low : I × ℂˣ →₀ ℤ) (hd : S.done = ∅)
    (hs : S.s (low + aExponent C q i a + aExponent C q j b) ≠ 0)
    (hne : aExponent C q i a + aExponent C q j b ≠ 0) :
    ¬ CanExpandAlong (IsAProductBelow C q) S low := by
  classical
  intro h
  have hβ : low + aProduct C q (Finsupp.single (i, a) 1 + Finsupp.single (j, b) 1) =
      low + aExponent C q i a + aExponent C q j b := by
    rw [aProduct_add, aProduct, aProduct, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), one_smul, one_smul, add_assoc]
  simpa [hd] using h.2.2 _ ⟨fun e => hne (by simpa [add_assoc] using e.symm), _, hβ⟩ hs

/-- In no steps exactly the start is reached. -/
theorem reachesAlong_zero (top : I × ℂˣ →₀ ℤ)
    (S : _root_.QuantumAffine.Algorithm.State I) (h : ReachesAlong C q (IsAProductBelow C q) top S 0) :
    S.s top = 1 ∧ ∀ n, n ≠ top → S.s n = 0 := by
  cases h
  exact ⟨Finsupp.single_eq_same, fun n hn => Finsupp.single_eq_of_ne hn⟩

/-- After `k` steps `k` monomials are expanded. -/
theorem reachesAlong_done (top : I × ℂˣ →₀ ℤ)
    {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) : S.done.card = k := by
  classical
  induction h with
  | start => simp [_root_.QuantumAffine.Algorithm.start]
  | @step S S' k m _ hm hE ih =>
    obtain ⟨-, -, L, -, rfl⟩ := hE
    simp [_root_.QuantumAffine.Algorithm.State.process, Finset.card_insert_of_notMem hm.1, ih]

/-- For `sl(2)` a run from `Y_a` along the order of the monomials does two steps and ends with
`Y_a + Y_{a q²}⁻¹`. -/
theorem reachesAlong_slTwo (a : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    ∃ S, ReachesAlong (CartanDatum.typeA 1) q (IsAProductBelow (CartanDatum.typeA 1) q) (Finsupp.single (0, a) 1) S 2 ∧
      S.IsFinished ∧ S.s (Finsupp.single (0, a * q ^ 2) (-1)) = 1 := by
  have hC := CartanDatum.isFiniteType_typeA 1
  obtain ⟨r, hr⟩ := exists_isWeightOrder hC
  obtain ⟨S, h, hf, -, hlow⟩ := QuantumAffineAlgorithmSanity.algorithm_slTwo q a hq hr
  exact ⟨S, reachesAlong_of_algorithmReaches _ q hC h, hf, hlow⟩

/-- The runs go downwards: in every state reached no monomial left is above an expanded one, so
none that appears later is either. -/
theorem reachesAlong_downwards (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (top : I × ℂˣ →₀ ℤ) {S : _root_.QuantumAffine.Algorithm.State I} {k : ℕ}
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) {n m : I × ℂˣ →₀ ℤ} (hn : n ∈ S.done)
    (hm : m ∉ S.done) (hs : S.s m ≠ 0) (β : I × ℂˣ →₀ ℕ) : n + aProduct C q β ≠ m := fun hβ => by
  obtain ⟨p, hp⟩ := h.exists_runInvariant hC hq
  exact hp.downwards n hn m hm hs ⟨fun e => hm (e ▸ hn), β, hβ⟩

/-- All finished runs have the same coefficients and colours, whatever choices they make. -/
theorem reachesAlong_finished_eq (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (top : I × ℂˣ →₀ ℤ) {S S' : _root_.QuantumAffine.Algorithm.State I} {k k' : ℕ}
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) (h' : ReachesAlong C q (IsAProductBelow C q) top S' k')
    (hf : S.IsFinished) (hf' : S'.IsFinished) : S.s = S'.s ∧ S.c = S'.c :=
  h.finished_eq hC hq h' hf hf'

/-- The algorithm of the source is given back: a finished run along the order of the monomials
has the coefficients and colours of every finished run along a total order of the weights. -/
theorem reachesAlong_finished_eq_algorithm (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) {r : (I → ℤ) → (I → ℤ) → Prop} (hr : IsWeightOrder C r)
    (top : I × ℂˣ →₀ ℤ) {S S' : _root_.QuantumAffine.Algorithm.State I} {k k' : ℕ}
    (h : ReachesAlong C q (IsAProductBelow C q) top S k) (h' : AlgorithmReaches C q r top S' k')
    (hf : S.IsFinished) (hf' : S'.IsFinished) : S.s = S'.s ∧ S.c = S'.c :=
  h.finished_eq_algorithmReaches hC hq hr h' hf hf'

/-- For `sl(2)` the first step from `Y_b Y_{b q²}` leaves `Y_b Y_{b q⁴}⁻¹` and, a factor `A`
lower, `Y_{b q²}⁻¹ Y_{b q⁴}⁻¹`: the first may go, the second waits, and in no run is the second
expanded with the first left. -/
theorem reachesAlong_string (b : ℂˣ) (hq : ¬ IsOfFinOrder q) :
    let top : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 2) 1
    let mid : Fin 1 × ℂˣ →₀ ℤ := Finsupp.single (0, b) 1 + Finsupp.single (0, b * q ^ 4) (-1)
    let low : Fin 1 × ℂˣ →₀ ℤ :=
      Finsupp.single (0, b * q ^ 2) (-1) + Finsupp.single (0, b * q ^ 4) (-1)
    (∃ S, ReachesAlong (CartanDatum.typeA 1) q (IsAProductBelow (CartanDatum.typeA 1) q) top S 1 ∧
      CanExpandAlong (IsAProductBelow (CartanDatum.typeA 1) q) S mid ∧
      S.s low = 1 ∧ low ∉ S.done ∧
      ¬ CanExpandAlong (IsAProductBelow (CartanDatum.typeA 1) q) S low) ∧
    ∀ S k, ReachesAlong (CartanDatum.typeA 1) q (IsAProductBelow (CartanDatum.typeA 1) q) top S k →
      low ∈ S.done → S.s mid ≠ 0 → mid ∈ S.done := by
  intro top mid low
  have hC := CartanDatum.isFiniteType_typeA 1
  have hlt : low + aProduct (CartanDatum.typeA 1) q (Finsupp.single (0, b * q) 1) = mid := by
    rw [aProduct, Finsupp.sum_single_index (by simp), one_smul,
      QuantumAffineQCharacterSanity.aExponent_slTwo, mul_inv_cancel_right, mul_assoc, ← pow_two]
    simp only [low, mid, Finsupp.single_neg]
    abel
  have hne : mid ≠ low := fun e => by
    have := congrFun (congrArg monomialWeight e) 0
    simp [low, mid, monomialWeight_single] at this
  obtain ⟨⟨S, hS⟩, hval⟩ := exists_expansion_start_string hq b
  obtain ⟨hd, hval⟩ := hval S hS
  obtain ⟨hmd, hms, -⟩ := hval mid (Or.inl rfl)
  obtain ⟨hld, hls, -⟩ := hval low (Or.inr rfl)
  refine ⟨⟨S, .step .start ((canExpandAlong_start _ q top top).2 rfl) hS,
    ⟨hmd, by simp [hms], fun m' ⟨hne', β, hβ⟩ hs' => ?_⟩, hls, hld,
    fun h => hmd (h.2.2 mid ⟨hne.symm, _, hlt⟩ (by simp [hms]))⟩,
    fun T k h hl hs => by_contra fun hm =>
      reachesAlong_downwards _ q hC hq top h hl hm hs _ hlt⟩
  -- only the first monomial is above the middle one
  rw [hd, Finset.mem_singleton]
  by_contra hm'
  obtain ⟨-, _, L, hL, rfl⟩ := hS
  have h0 : L 0 m' ≠ 0 := fun h0 => hs' (by
    simp [_root_.QuantumAffine.Algorithm.State.process, hm',
      _root_.QuantumAffine.Algorithm.State.newColour, _root_.QuantumAffine.Algorithm.start, h0])
  obtain ⟨γ, hγ⟩ := ((hL 0 (by simp [_root_.QuantumAffine.Algorithm.start])).spec hq).2.1 m' h0
  have hw := congrFun (congrArg monomialWeight hβ) 0
  have hw' := congrFun (congrArg monomialWeight
    (sub_sum_add_aProduct (C := CartanDatum.typeA 1) (q := q) (j := 0) (m := top) γ)) 0
  rw [← hγ, map_add, monomialWeight_aProduct] at hw'
  rw [map_add, monomialWeight_aProduct] at hw
  simp [mid, top, monomialWeight_single, Matrix.mulVec, dotProduct, CartanDatum.typeA,
    CartanDatum.ofSymm, CartanMatrix.A] at hw hw'
  have h1 : ∀ δ : Fin 1 × ℂˣ →₀ ℕ, (δ.mapDomain Prod.fst) (0 : Fin 1) = 0 → δ = 0 := fun δ hδ =>
    Finsupp.ext fun x => by
      by_contra hx
      obtain ⟨η, rfl⟩ := le_iff_exists_add.1
        (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hx) : Finsupp.single x 1 ≤ δ)
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
        Subsingleton.elim x.1 (0 : Fin 1), Finsupp.single_eq_same] at hδ
      omega
  rcases Nat.eq_zero_or_pos ((β.mapDomain Prod.fst) (0 : Fin 1)) with hb | hb
  · exact hne' (by rw [← hβ, h1 β hb]; simp [aProduct])
  · refine hm' ?_
    rw [hγ]
    have : γ.mapDomain (Prod.mk (0 : Fin 1)) = 0 := h1 _ (by omega)
    have hγ0 : γ = 0 := Finsupp.mapDomain_injective (fun _ _ h => (Prod.mk.injEq ..).mp h |>.2)
      (this.trans Finsupp.mapDomain_zero.symm)
    simp [hγ0]

end QuantumAffineMonomialOrderSanity

end QuantumGroup
