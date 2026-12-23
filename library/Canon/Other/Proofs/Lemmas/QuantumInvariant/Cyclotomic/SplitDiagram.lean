import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingFramed
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.HabiroExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.Series
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.FramingChange

/-!
# Algebraically split framed links as closed braids

Let the linking matrix of a framed link be diagonal with entries `±1`. With all framings changed
to zero it is the blackboard closure of an ascending word that moves every position, or a circle,
and the change of framings multiplies the value in colours `n + 1` by `A ^ (∑ ± n_i (n_i + 2))`.
So the cyclotomic expansions of these closures give the framed link an element of the Habiro
ring that takes its value `τ_ζ` at every root of unity, and this value lies in `ℤ[ζ]`.

## Main results

* `Canon.SpatialFramedLink.exists_representsFramed_of_diagonal`
* `Canon.SpatialFramedLink.exists_cyclotomicExpansion_of_diagonal`
* `Canon.SpatialFramedLink.exists_habiroRing_isWRTValue_iff_of_diagonal`
* `Canon.SpatialFramedLink.mem_adjoin_of_isWRTValue_of_diagonal`
-/

noncomputable section

open Finset LaurentPolynomial
open scoped Manifold

namespace Canon

open BraidGroup

/-- Substituting the variable for itself changes nothing. -/
theorem evalAt_variable (f : ℤ[T;T⁻¹]) :
    Skein.SpaceBracket.evalAt (isUnit_T (R := ℤ) 1).unit f = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg]
  | C_mul_T n a =>
    rw [map_mul, Skein.SpaceBracket.evalAt_T, T_unit_zpow, mul_comm]
    simp [Skein.SpaceBracket.evalAt, mul_comm]

namespace BraidWord

/-- The closure of the word without letters on one strand has the cyclotomic expansion of `[n]`,
with divisible coefficients and the parity of the colour. -/
theorem exists_cyclotomicExpansion_nil :
    ∃ c : ((closureDiagram ([] : BraidWord 1)).Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
          qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : (closureDiagram ([] : BraidWord 1)).Component → ℕ), (∀ x, n x < N) →
        (closureDiagram ([] : BraidWord 1)).framedColoredJones (fun x => n x + 1) =
            quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) ∧
          negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) =
            (-1) ^ (∑ x, n x) * ∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) := by
  classical
  set D := closureDiagram ([] : BraidWord 1)
  have hnc : D.numCrossings = 0 := rfl
  have hcard : Fintype.card D.Component = 1 := rfl
  let _ : Unique D.Component := (Fintype.equivFinOfCardEq hcard).unique
  refine ⟨fun p => if p default = 0 then 1 else 0, fun p x => ?_, fun N n hn => ?_⟩
  · rw [Unique.eq_default x]
    dsimp only
    split_ifs with h
    · simp [h, qNat_one]
    · exact dvd_zero _
  have hsum : ∑ p ∈ Fintype.piFinset fun _ : D.Component => range N,
      (if p default = 0 then 1 else 0) *
        ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) =
      cyclotomicBasis (isUnit_T (R := ℤ) 1).unit 0 (n default) := by
    rw [sum_eq_single (fun _ => 0), if_pos rfl, one_mul, Fintype.prod_unique]
    · intro p _ hp
      rw [if_neg fun h => hp (funext fun x => by rw [Unique.eq_default x, h]), zero_mul]
    · exact fun h => (h (Fintype.mem_piFinset.2 fun x =>
        mem_range.2 (lt_of_le_of_lt (Nat.zero_le _) (hn x)))).elim
  rw [hsum, Fintype.sum_unique, negateVariable_cyclotomicBasis]
  refine ⟨?_, by simp [twistExponent]⟩
  rw [LinkDiagram.framedColoredJones, LinkDiagram.coloredBracket_of_numCrossings_eq_zero _ hnc,
    Fintype.prod_unique, Fintype.prod_unique]
  have hs : D.selfWrithe default = 0 := by
    have : IsEmpty (Fin D.numCrossings) := Fin.isEmpty'
    simp [LinkDiagram.selfWrithe]
  have hu : (Polynomial.Chebyshev.S ℤ ((n default : ℕ) : ℤ)).eval₂
      (Int.castRingHom ℤ[T;T⁻¹]) circleValue = unknotColourValue (n default) := by
    rw [unknotColourValue, ← Polynomial.Chebyshev.map_S (Int.castRingHom ℤ[T;T⁻¹]),
      Polynomial.eval_map]
  rw [hs, show (((n default + 1 : ℕ) : ℤ) - 1) = ((n default : ℕ) : ℤ) by push_cast; ring, hu,
    unknotColourValue_eq, zero_add, mul_one, Int.coe_negOnePow_natCast, map_pow, map_neg,
    map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [cyclotomicBasis, qBraceProd_zero, mul_one,
    show qBinom (isUnit_T (R := ℤ) 1).unit (n default + 0 + 1) (2 * 0 + 1) =
      qNat (isUnit_T (R := ℤ) 1).unit (n default + 1) by
      simpa [qNat_one] using qNat_mul_qBinom (isUnit_T (R := ℤ) 1).unit (n default + 1) 0,
    bracketQInt, map_qNat, ← Nat.cast_add_one, qInt_natCast]
  congr 1
  exact Units.ext (by simp [quantumSquare])

end BraidWord

namespace SpatialFramedLink

open Skein.SpaceBracket

/-- A framed link with diagonal linking matrix `±1` is, up to the twist of the framings, the
blackboard closure of an ascending word or of a circle, without linking and framing. -/
theorem exists_representsFramed_of_diagonal (L : SpatialFramedLink)
    (w : Fin L.numComponents → ℤˣ)
    (hw : L.linkingMatrix = Matrix.diagonal fun i => (w i : ℤ)) (h0 : L.numComponents ≠ 0) :
    ∃ (m : ℕ) (b : BraidWord (m + 1)) (F : SpatialFramedLink) (D : LinkDiagram)
      (κ : D.Component ≃ b.closureDiagram.Component) (u : D.Component → ℤˣ),
      (m = 0 ∧ b = [] ∨ 0 < m ∧ BraidWord.IsAscending b ∧ ∀ p, BraidWord.IsTouched b p) ∧
      b.closureDiagram.RepresentsFramed F ∧ b.closureDiagram.doubledLinkingMatrix = 0 ∧
      D.RepresentsFramed L ∧ D.doubledLinkingMatrix = Matrix.diagonal (fun x => 2 * (u x : ℤ)) ∧
      ∀ n : D.Component → ℕ, D.framedColoredJones (fun x => n x + 1) =
        T (∑ x, (u x : ℤ) * ((n x : ℤ) * (n x + 2))) *
          b.closureDiagram.framedColoredJones (fun y => n (κ.symm y) + 1) := by
  classical
  obtain ⟨K, f, hf⟩ := L
  obtain ⟨⟨K', g, hg⟩, rfl, hg0⟩ := exists_toLink_eq_framingNumber K 0
  obtain ⟨m, b, hb, hshape⟩ :=
    exists_isAscending_representsFramed (⟨K', g, hg⟩ : SpatialFramedLink) hg0 h0
  obtain ⟨D, hD⟩ := (⟨K', f, hf⟩ : SpatialFramedLink).exists_representsFramed
  obtain ⟨κD, hlkD, hD'⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  obtain ⟨κE, hlkE, hE'⟩ := hb.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have hF0 : ∀ i j, (⟨K', g, hg⟩ : SpatialFramedLink).linkingMatrix i j = 0 := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · exact (dif_pos rfl).trans (hg0 i)
    · have := congrFun₂ hw i j
      rw [Matrix.diagonal_apply_ne _ hij] at this
      exact (dif_neg hij).trans ((dif_neg hij).symm.trans this)
  have hE0 : b.closureDiagram.doubledLinkingMatrix = 0 := Matrix.ext fun x y => by
    rw [hlkE, hF0, mul_zero, Matrix.zero_apply]
  have hD0 : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * (w (κD x) : ℤ) :=
    Matrix.ext fun x y => by
      rw [hlkD, hw]
      simp [Matrix.diagonal_apply]
  have hsD : ∀ x, D.selfWrithe x = (w (κD x) : ℤ) := fun x => by
    have := (D.doubledLinkingMatrix_self x).symm.trans (congrFun₂ hD0 x x)
    rw [Matrix.diagonal_apply_eq] at this
    omega
  have hsE : ∀ y, b.closureDiagram.selfWrithe y = 0 := fun y => by
    have := (b.closureDiagram.doubledLinkingMatrix_self y).symm.trans (congrFun₂ hE0 y y)
    simpa using this
  refine ⟨m, b, _, D, κD.trans κE.symm, fun x => w (κD x), hshape, hb, hE0, hD, hD0, fun n => ?_⟩
  set c : Fin K'.numComponents → ℕ := fun i => n (κD.symm i)
  have eD : D.coloredBracket (fun x => ((n x + 1 : ℕ) : ℤ) - 1) = Skein.SpaceBracket.threadValue
      (isUnit_T (R := ℤ) 1).unit (⟨K', f, hf⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K'.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i : ℤ)) := by
    refine (evalAt_variable _).symm.trans (((congrArg (evalAt _)
      (congrArg D.coloredBracket (funext fun x => ?_))).trans (hD' fun i => (c i : ℤ))))
    simp [c]
  have eE : b.closureDiagram.coloredBracket
      (fun y => ((n ((κD.trans κE.symm).symm y) + 1 : ℕ) : ℤ) - 1) =
      Skein.SpaceBracket.threadValue (isUnit_T (R := ℤ) 1).unit
      (⟨K', g, hg⟩ : SpatialFramedLink).toFramedLink
      (fun i : Fin K'.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i : ℤ)) := by
    refine (evalAt_variable _).symm.trans (((congrArg (evalAt _)
      (congrArg b.closureDiagram.coloredBracket (funext fun y => ?_))).trans
        (hE' fun i => (c i : ℤ))))
    simp [c]
  have hfr : ∀ i, (⟨K', f, hf⟩ : SpatialFramedLink).framingNumber i -
      (⟨K', g, hg⟩ : SpatialFramedLink).framingNumber i = (w i : ℤ) := fun i => by
    have := congrFun₂ hw i i
    rw [Matrix.diagonal_apply_eq, show (⟨K', f, hf⟩ : SpatialFramedLink).linkingMatrix i i =
      (⟨K', f, hf⟩ : SpatialFramedLink).framingNumber i from dif_pos rfl] at this
    rw [this, hg0 i, sub_zero]
  rw [LinkDiagram.framedColoredJones, LinkDiagram.framedColoredJones, eD, eE,
    threadValue_colour_of_framing K' hg hf (fun i => (c i : ℤ))]
  simp only [hfr, hsD, hsE, ← mul_assoc]
  congr 1
  have hT : ∀ (e : D.Component → ℤ) (t : Finset D.Component),
      (T (∑ x ∈ t, e x) : ℤ[T;T⁻¹]) = ∏ x ∈ t, T (e x) := fun e t => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => rw [sum_cons, prod_cons, T_add, ih]
  rw [hT, map_prod, map_prod, ← κD.prod_comp, ← (κD.trans κE.symm).prod_comp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  simp only [c, Equiv.symm_apply_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zero_add,
    mul_one, mul_zpow, ← zpow_mul, Units.val_mul, T_unit_zpow]
  rw [show (((-1 : ℤ[T;T⁻¹]ˣ) ^ ((n x : ℤ) * (w (κD x) : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C ((((n x : ℤ) * (w (κD x) : ℤ)).negOnePow : ℤ)) by
    rw [Int.negOnePow_def]
    have h2 : Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) = -1 := Units.ext (by simp)
    rw [← h2, ← map_zpow, Units.coe_map]
    rfl, ← mul_assoc, ← map_mul, ← Units.val_mul, ← Int.negOnePow_add, mul_comm (T _)]
  congr 2
  · congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨(n x : ℤ) * (w (κD x) : ℤ), by ring⟩
  · ring

/-- The diagrams of a framed link with linking matrix diagonal with entries `±1` have cyclotomic
expansions with divisible coefficients and values of the parity of the colours. -/
theorem exists_cyclotomicExpansion_of_diagonal (L : SpatialFramedLink)
    (w : Fin L.numComponents → ℤˣ)
    (hw : L.linkingMatrix = Matrix.diagonal fun i => (w i : ℤ))
    {D : LinkDiagram} (hD : D.RepresentsFramed L) {u : D.Component → ℤˣ}
    (hu : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * (u x : ℤ)) :
    ∃ c : (D.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ N, D.HasCyclotomicExpansion u N c) ∧
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : D.Component → ℕ), (∀ i, n i < N) →
        negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
            c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
          (-1) ^ (∑ i, n i) * ∑ p ∈ Fintype.piFinset fun _ => range N,
            c p * ∏ i, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i) := by
  classical
  rcases eq_or_ne L.numComponents 0 with h0 | h0
  · obtain ⟨κ, -⟩ := hD.exists_cable_represents
    have : IsEmpty (Fin L.numComponents) := h0 ▸ Fin.isEmpty'
    have : IsEmpty D.Component := κ.isEmpty
    refine ⟨fun _ => 1, fun N n _ => ?_, fun _ i => isEmptyElim i, fun N n _ => by simp⟩
    rw [show (fun i => n i + 1) = fun _ => 1 from funext fun x => isEmptyElim x,
      LinkDiagram.framedColoredJones_one]
    simp
  obtain ⟨m, b, F, D₀, κ₀, u₀, hshape, hb, hE0, hD₀, hu₀, hcol₀⟩ :=
    L.exists_representsFramed_of_diagonal w hw h0
  obtain ⟨e, hself, he⟩ :=
    hD.exists_coloredBracket_eq hD₀ (isIsotopicUnoriented_refl L)
  have hfcj : ∀ n : D₀.Component → ℕ,
      D.framedColoredJones (n ∘ e) = D₀.framedColoredJones n := fun n => by
    unfold LinkDiagram.framedColoredJones
    rw [← e.prod_comp, ← he]
    simp only [Function.comp_def, hself]
  have hu' : ∀ x, u x = u₀ (e x) := fun x => by
    have h₀ := (D₀.doubledLinkingMatrix_self (e x)).symm.trans (congrFun₂ hu₀ (e x) (e x))
    have h₁ := (D.doubledLinkingMatrix_self x).symm.trans (congrFun₂ hu x x)
    rw [Matrix.diagonal_apply_eq] at h₀ h₁
    rw [hself x] at h₁
    exact Units.ext (by omega)
  set κ : D.Component ≃ b.closureDiagram.Component := e.trans κ₀
  have hcol : ∀ n : D.Component → ℕ, D.framedColoredJones (fun x => n x + 1) =
      T (∑ x, (u x : ℤ) * ((n x : ℤ) * (n x + 2))) *
        b.closureDiagram.framedColoredJones (fun y => n (κ.symm y) + 1) := fun n => by
    have := hcol₀ (n ∘ e.symm)
    rw [← hfcj, ← e.sum_comp] at this
    simpa [Function.comp_def, hu', κ] using this
  obtain ⟨c, hdiv, hc⟩ : ∃ c : (b.closureDiagram.Component → ℕ) → ℤ[T;T⁻¹],
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : b.closureDiagram.Component → ℕ), (∀ x, n x < N) →
        b.closureDiagram.framedColoredJones (fun x => n x + 1) =
            quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) ∧
          negateVariable (∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x)) =
            (-1) ^ (∑ x, n x) * ∑ p ∈ Fintype.piFinset fun _ => range N,
              c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) := by
    rcases hshape with ⟨rfl, rfl⟩ | ⟨hm, hasc, ht⟩
    · exact BraidWord.exists_cyclotomicExpansion_nil
    · exact BraidWord.exists_cyclotomicExpansion ht (Nat.succ_pos m) hasc hE0
  have hsum : ∀ (N : ℕ) (n : D.Component → ℕ),
      ∑ p ∈ Fintype.piFinset fun _ : D.Component => range N,
        c (p ∘ κ.symm) * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) =
      ∑ p ∈ Fintype.piFinset fun _ : b.closureDiagram.Component => range N,
        c p * ∏ y, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p y) (n (κ.symm y)) := fun N n => by
    refine sum_nbij' (· ∘ κ.symm) (· ∘ κ) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => by funext x; simp) (fun p _ => by funext x; simp) fun p _ => ?_
    · simp only [Fintype.mem_piFinset] at hp ⊢
      exact fun y => hp _
    · simp only [Fintype.mem_piFinset] at hp ⊢
      exact fun x => hp _
    · congr 1
      exact Fintype.prod_equiv κ _ _ fun x => by simp
  refine ⟨fun p => c (p ∘ κ.symm), fun N n hn => ?_, fun p i => ?_, fun N n hn => ?_⟩
  · rw [hsum, hcol, (hc N (fun y => n (κ.symm y)) fun y => hn _).1]
  · simpa using hdiv (p ∘ κ.symm) (κ i)
  · rw [hsum, ← κ.symm.sum_comp n]
    exact (hc N (fun y => n (κ.symm y)) fun y => hn _).2

/-- A framed link with diagonal linking matrix `±1` has an element of the Habiro ring whose values
at the roots of unity are its `τ_ζ`. -/
theorem exists_habiroRing_isWRTValue_iff_of_diagonal (L : SpatialFramedLink)
    (w : Fin L.numComponents → ℤˣ)
    (hw : L.linkingMatrix = Matrix.diagonal fun i => (w i : ℤ)) :
    ∃ J : HabiroRing ℤ, ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ),
        L.IsWRTValue r z x ↔ x = HabiroRing.eval ((z : ℂ) ^ 4) h J := by
  classical
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
  have hu : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * (w (κ x) : ℤ) :=
    Matrix.ext fun x y => by
      rw [hκ, hw]
      simp [Matrix.diagonal_apply]
  obtain ⟨c, hc, hdiv, hpar⟩ := L.exists_cyclotomicExpansion_of_diagonal w hw hD hu
  obtain ⟨J, hJ⟩ := LinkDiagram.exists_habiroRing_wrtValue hu hc hdiv hpar
  exact ⟨J, fun r z hr hz h x => (hD.isWRTValue_iff r z x).trans (by rw [hJ r z hr hz h])⟩

/-- The values `τ_ζ` of an algebraically split link with framings `±1` lie in `ℤ[ζ]`. -/
theorem mem_adjoin_of_isWRTValue_of_diagonal (L : SpatialFramedLink)
    (g : Fin L.numComponents → ℤ) (hg : ∀ i, IsUnit (g i))
    (hL : L.linkingMatrix = Matrix.diagonal g) {r : ℕ} (hr : 1 ≤ r) {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) {x : ℂ} (hx : L.IsWRTValue r z x) :
    x ∈ Algebra.adjoin ℤ ({(z : ℂ) ^ 4} : Set ℂ) := by
  obtain ⟨J, hJ⟩ := L.exists_habiroRing_isWRTValue_iff_of_diagonal (fun i => (hg i).unit)
    (by simpa using hL)
  have h : IsOfFinOrder ((z : ℂ) ^ 4) := isOfFinOrder_iff_pow_eq_one.2
    ⟨r, by omega, by rw [← pow_mul, hz.pow_eq_one]⟩
  rw [(hJ r z hr hz h x).1 hx]
  exact HabiroRing.eval_mem_adjoin h J

end SpatialFramedLink

end Canon
