import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.CartanFactor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Intertwine

/-!
# The R-matrix exchanges the comultiplication with its opposite

A map `ev` of the completed tensor square of the symbols into an algebra over a field evaluates at
a pair of representations of the quantum group with commuting images when it kills the relations
and takes the symbols in the two legs to the images of the generators. An element whose value is
the quasi-R-matrix times the value of a Cartan factor then satisfies `Δᵒᵖ(x) R = R Δ(x)` there.

## Main results

* `Canon.FormalQuantumGroup.IsPairEvaluation.isCartanFactor`: the value of a Cartan factor.
* `Canon.FormalQuantumGroup.IsPairEvaluation.flip_comul_mul`: the relation at an evaluation.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon

namespace HAdic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

end HAdic

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {K : Type*} [Field K] {qK : Kˣ} {A : Type*} [Ring A]
  [Algebra K A]

/-- The value of a symbol in a leg under a map out of the completed tensor square. -/
def legValue (ev : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+* A) (p : Fin 2) : Free I k →+* A :=
  (ev.comp (legSeries (k := k) (A := Free I k) p).toRingHom).comp C

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- The value at a symbol expression placed in a leg. -/
theorem legValue_apply (ev : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+* A) (p : Fin 2)
    (x : Free I k) : legValue ev p x = ev (legSeries p (C x)) := rfl

/-- A map out of the completed tensor square evaluates at a pair of representations with commuting
images: it kills the relations and takes `E i`, `F i` and `K i` in the two legs to their images. -/
structure IsPairEvaluation (d : I → kˣ) (ev : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+* A)
    (π π' : QuantumGroup D.rootLattice qK →ₐ[K] A) : Prop where
  map_rel : ∀ x ∈ relationIdeal d D.a 2, ev x = 0
  left_E : ∀ j, ev (legSeries 0 (C (freeE j))) = π (QuantumGroup.E j)
  left_F : ∀ j, ev (legSeries 0 (C (freeF j))) = π (QuantumGroup.F j)
  left_Ki : ∀ j, ev (legSeries 0 (kSeries d j (freeH j))) = π (QuantumGroup.Ki j)
  right_E : ∀ j, ev (legSeries 1 (C (freeE j))) = π' (QuantumGroup.E j)
  right_F : ∀ j, ev (legSeries 1 (C (freeF j))) = π' (QuantumGroup.F j)
  right_Ki : ∀ j, ev (legSeries 1 (kSeries d j (freeH j))) = π' (QuantumGroup.Ki j)

namespace IsPairEvaluation

variable {ev : PowerSeries (⨂[k] _ : Fin 2, Free I k) →+* A}
  {π π' : QuantumGroup D.rootLattice qK →ₐ[K] A} (h : IsPairEvaluation d ev π π')

omit [Fintype I] [DecidableEq I] in
include h in
/-- A pair evaluation takes congruent series to equal values. -/
theorem map_eq {x y : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hxy : x - y ∈ relationIdeal d D.a 2) : ev x = ev y :=
  sub_eq_zero.1 (by rw [← map_sub]; exact h.map_rel _ hxy)

omit [Fintype I] [DecidableEq I] in
/-- The inverse `K_i⁻¹` in a leg. -/
theorem map_kSeries_neg (σ : QuantumGroup D.rootLattice qK →ₐ[K] A) (p : Fin 2) (j : I)
    (hσ : ev (legSeries p (kSeries d j (freeH j))) = σ (QuantumGroup.Ki j)) :
    ev (legSeries p (kSeries d j (-freeH j))) =
      σ (QuantumGroup.K (-D.rootLattice.root j)) := by
  refine left_inv_eq_right_inv (a := ev (legSeries p (kSeries d j (freeH j)))) ?_ ?_
  · rw [← map_mul, ← map_mul, kSeries, kSeries, smul_neg, expSeries_neg_mul, map_one, map_one]
  · rw [hσ, ← map_mul, QuantumGroup.Ki_mul_K_neg, map_one]

omit [Fintype I] [DecidableEq I] in
/-- What commutes with the images of the `K i` commutes with those of every `K γ`. -/
theorem commute_map_K {σ : QuantumGroup D.rootLattice qK →ₐ[K] A} {C' : A}
    (hC : ∀ i, Commute C' (σ (QuantumGroup.Ki i))) (γ : I →₀ ℤ) :
    Commute C' (σ (QuantumGroup.K γ)) := by
  let s : AddSubgroup (I →₀ ℤ) :=
    { carrier := {γ | Commute C' (σ (QuantumGroup.K γ))}
      zero_mem' := by
        show Commute C' (σ (QuantumGroup.K 0))
        simp
      add_mem' := fun {x y} hx hy ↦ by
        show Commute C' (σ (QuantumGroup.K (x + y)))
        rw [← QuantumGroup.K_mul_K, map_mul]
        exact Commute.mul_right hx hy
      neg_mem' := fun {x} hx ↦ by
        let u : Aˣ := ⟨σ (QuantumGroup.K x), σ (QuantumGroup.K (-x)),
          by rw [← map_mul, QuantumGroup.K_mul_K_neg, map_one],
          by rw [← map_mul, QuantumGroup.K_neg_mul_K, map_one]⟩
        exact (Commute.units_inv_right (u := u) hx : _) }
  change γ ∈ s
  induction γ using Finsupp.induction_linear with
  | zero => exact s.zero_mem
  | add x y hx hy => exact s.add_mem hx hy
  | single i z =>
    rw [show Finsupp.single i z = z • Finsupp.single i (1 : ℤ) by simp]
    exact s.zsmul_mem (hC i) z

variable {c : I → I → k}
  (hcl : ∀ j m, ∑ l, (D.a l j : k) * c l m = if m = j then half d j else 0)
  (hcr : ∀ j l, ∑ m, (D.a m j : k) * c l m = if l = j then half d j else 0)

include h hcl hcr in
/-- The value of a Cartan factor is a Cartan factor of the pair of representations. -/
theorem isCartanFactor :
    QuantumGroup.IsCartanFactor π π' (ev (expSeries (k := k) (cartanPairExponent c))) := by
  have neg_smul_eq : ∀ i, (-half d i) • freeH (k := k) i = half d i • -freeH i := fun i ↦ by
    rw [neg_smul, smul_neg]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun γ ↦ commute_map_K (fun i ↦ ?_) γ,
    fun γ ↦ commute_map_K (fun i ↦ ?_) γ⟩
  · have := h.map_eq (cartanExp_mul_left c (hasWeight_freeE (d := d) (a := D.a) 0 j) (hcl j))
    rwa [map_mul, map_mul, map_mul, show legSeries (k := k) (1 : Fin 2)
      (expSeries (k := k) (half d j • freeH j)) = legSeries 1 (kSeries d j (freeH j)) from rfl,
      h.left_E, h.right_Ki] at this
  · have := h.map_eq (cartanExp_mul_left (t := -half d j) (j := j) c
      (hasWeight_freeF (d := d) (a := D.a) 0 j) fun m ↦ by
        simp only [neg_mul, Finset.sum_neg_distrib, hcl j m]
        split_ifs <;> simp)
    rwa [map_mul, map_mul, map_mul, neg_smul_eq, show legSeries (k := k) (1 : Fin 2)
      (expSeries (k := k) (half d j • -freeH j)) = legSeries 1 (kSeries d j (-freeH j)) from rfl,
      h.left_F, map_kSeries_neg π' 1 j (h.right_Ki j)] at this
  · have := h.map_eq (cartanExp_mul_right c (hasWeight_freeE (d := d) (a := D.a) 1 j) (hcr j))
    rwa [map_mul, map_mul, map_mul, show legSeries (k := k) (0 : Fin 2)
      (expSeries (k := k) (half d j • freeH j)) = legSeries 0 (kSeries d j (freeH j)) from rfl,
      h.right_E, h.left_Ki] at this
  · have := h.map_eq (cartanExp_mul_right (t := -half d j) (j := j) c
      (hasWeight_freeF (d := d) (a := D.a) 1 j) fun l ↦ by
        simp only [neg_mul, Finset.sum_neg_distrib, hcr j l]
        split_ifs <;> simp)
    rwa [map_mul, map_mul, map_mul, neg_smul_eq, show legSeries (k := k) (0 : Fin 2)
      (expSeries (k := k) (half d j • -freeH j)) = legSeries 0 (kSeries d j (-freeH j)) from rfl,
      h.right_F, map_kSeries_neg π 0 j (h.left_Ki j)] at this
  · rw [← h.left_Ki]
    have := h.map_eq (cartanExp_commute_exp c 0 i (half d i))
    rwa [map_mul, map_mul] at this
  · rw [← h.right_Ki]
    have := h.map_eq (cartanExp_commute_exp c 1 i (half d i))
    rwa [map_mul, map_mul] at this

omit [Fintype I] [DecidableEq I] in
include h in
/-- The commutator of the value of `H i` in a leg with those of `E j` and `F j` in it. -/
theorem commutator_legValue (p : Fin 2) (i j : I) :
    legValue ev p (freeH i) * legValue ev p (freeE j) -
        legValue ev p (freeE j) * legValue ev p (freeH i) = D.a i j • legValue ev p (freeE j) ∧
      legValue ev p (freeH i) * legValue ev p (freeF j) -
        legValue ev p (freeF j) * legValue ev p (freeH i) =
          -(D.a i j • legValue ev p (freeF j)) := by
  have key : ∀ x, Rel d D.a (C x) → legValue ev p x = 0 := fun x hx ↦
    h.map_rel _ (HAdic.subset_closedSpan _ ⟨p, _, hx, rfl⟩)
  constructor
  · have := key _ (Rel.H_E (d := d) (a := D.a) i j)
    rwa [Int.cast_smul_eq_zsmul, map_sub, map_sub, map_mul, map_mul, map_zsmul, sub_eq_zero] at this
  · have := key _ (Rel.H_F (d := d) (a := D.a) i j)
    rwa [Int.cast_smul_eq_zsmul, map_add, map_sub, map_mul, map_mul, map_zsmul,
      add_eq_zero_iff_eq_neg] at this

variable {N : ℕ} {w : List I} (hq : ∀ n : ℕ, 0 < n → qK ^ n ≠ 1) (hD : D.IsFiniteType)
  (hw : D.IsLongestWord w) (hc : ∀ x y, Commute (π x) (π' y))
  (hN : QuantumGroup.IsRootNilpotent π π' N w)
  {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  (hR : ev R = QuantumGroup.quasiRMatrix π π' N w * ev (expSeries (k := k) (cartanPairExponent c)))

include h hcl hcr hq hD hw hc hN hR in
/-- `Δᵒᵖ(x) R = R Δ(x)` at a pair evaluation, on every symbol. -/
theorem flip_comul_mul (x : Free I k) :
    ev (HAdic.flip (drinfeldJimboComul d x) * R - R * drinfeldJimboComul d x) = 0 := by
  have hC := h.isCartanFactor hcl hcr
  have hflip : ∀ (p : Fin 2) (u : PowerSeries (Free I k)), HAdic.flip (legSeries (k := k) p u) =
      legSeries (k := k) ((⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) p) u := fun p u ↦
    HAdic.mapAlgHom_placeLegs_legSeries _ p u
  suffices ev (HAdic.flip (drinfeldJimboComul d x)) * ev R =
      ev R * ev (drinfeldJimboComul d x) by rw [map_sub, map_mul, map_mul, this, sub_self]
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← map_mul, ← map_mul, Algebra.commutes]
  | grade1 g =>
    rw [hR]
    rcases g with i | j | j
    · rw [drinfeldJimboComul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_add HAdic.flip, hflip,
        hflip, map_add, map_add]
      change (legValue ev 1 (freeH i) + legValue ev 0 (freeH i)) * _ =
        _ * (legValue ev 0 (freeH i) + legValue ev 1 (freeH i))
      rw [add_comm (legValue ev 1 (freeH i))]
      refine (Commute.mul_right ?_ ?_).eq
      · have hcross : ∀ p p' : Fin 2, p ≠ p' → ∀ y z : Free I k,
            Commute (legValue ev p y) (legValue ev p' z) := fun p p' hp y z ↦ by
          simp only [legValue_apply, legSeries_C_apply]
          exact ((commute_singleAlgHom hp y z).map C).map ev
        refine QuantumGroup.commute_quasiRMatrix_of_commutator hq hD hw.1 (fun j ↦ (D.a i j : K))
          (fun j ↦ ?_) fun j ↦ ?_
        · rw [← h.left_E, Int.cast_smul_eq_zsmul, ← legValue_apply, add_mul, mul_add,
            (hcross 1 0 (by decide) (freeH i) (freeE j)).eq, ← (h.commutator_legValue 0 i j).1]
          abel
        · rw [← h.right_F, Int.cast_smul_eq_zsmul, ← legValue_apply, add_mul, mul_add,
            (hcross 0 1 (by decide) (freeH i) (freeF j)).eq, ← (h.commutator_legValue 1 i j).2]
          abel
      · have key : ∀ p, Commute (legValue ev p (freeH i))
            (ev (expSeries (k := k) (cartanPairExponent c))) := fun p ↦ by
          have := h.map_eq (cartanExp_commute_H c p i)
          rw [map_mul, map_mul] at this
          exact (this : _).symm
        exact (key 0).add_left (key 1)
    · rw [drinfeldJimboComul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
        map_add HAdic.flip, map_mul HAdic.flip, hflip, hflip, hflip, map_add, map_add, map_mul,
        map_mul]
      change (ev (legSeries 1 (C (freeE j))) + ev (legSeries 1 (kSeries d j (-freeH j))) *
        ev (legSeries 0 (C (freeE j)))) * _ = _
      rw [h.right_E, h.left_E, map_kSeries_neg π' 1 j (h.right_Ki j),
        map_kSeries_neg π 0 j (h.left_Ki j), ← (hc _ _).eq]
      exact (hC.quasiRMatrix_mul_E hq hD hw hc hN j).symm
    · rw [drinfeldJimboComul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inr,
        map_add HAdic.flip, map_mul HAdic.flip, hflip, hflip, hflip, map_add, map_add, map_mul,
        map_mul]
      change (ev (legSeries 1 (C (freeF j))) * ev (legSeries 0 (kSeries d j (freeH j))) +
        ev (legSeries 0 (C (freeF j)))) * _ = _
      rw [h.right_F, h.left_F, h.left_Ki, h.right_Ki, ← (hc _ _).eq]
      exact (hC.quasiRMatrix_mul_F hq hD hw hc hN j).symm
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, add_mul, mul_add, ha, hb]

end IsPairEvaluation

end FormalQuantumGroup

end Canon

end
