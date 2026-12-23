import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Value
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Doubling strands with beads

Some of the strands are replaced by two parallels each: a bead `h` on such a strand becomes the two
factors of `Δ h` on the parallels. The legs of an R-matrix become the legs of the crossings of the
parallels.

## Main definitions

* `Canon.BraidBeads.Doubling`: the names of the parallels.
* `Canon.BraidBeads.Doubling.double`: the map on beads.

## Main results

* `Canon.IsUniversalRMatrix.map_comul_fst`, `Canon.IsUniversalRMatrix.map_comul_snd`: the hexagon
  relations under algebra maps.
* `Canon.BraidBeads.Doubling.double_legs`: the legs of a crossing, doubled.
-/

noncomputable section

open scoped TensorProduct
open Function Coalgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-- `Δ` on the first leg of an R-matrix, under three algebra maps. -/
theorem IsUniversalRMatrix.map_comul_fst (hR : IsUniversalRMatrix R) {S : Type*} [Ring S]
    [Algebra k S] (f g h : H →ₐ[k] S) (hfg : ∀ x y, Commute (f x) (g y))
    (hgh : ∀ x y, Commute (g x) (h y)) :
    LinearMap.mul' k S (TensorProduct.map
        (((Algebra.TensorProduct.lift f g hfg).comp (Bialgebra.comulAlgHom k H)).toLinearMap)
        h.toLinearMap R) =
      LinearMap.mul' k S (TensorProduct.map f.toLinearMap h.toLinearMap R) *
        LinearMap.mul' k S (TensorProduct.map g.toLinearMap h.toLinearMap R) := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] S :=
    LinearMap.mul' k S ∘ₗ TensorProduct.map (Algebra.TensorProduct.lift f g hfg).toLinearMap
      h.toLinearMap
  have e := congrArg F (hR.sum_comul_tmul hs)
  simp only [F, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, map_mul] at e
  simp only [hs, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]
  rw [← mul_assoc (g i.1), (hgh _ _).eq, mul_assoc]

/-- `Δ` on the second leg of an R-matrix, under three algebra maps. -/
theorem IsUniversalRMatrix.map_comul_snd (hR : IsUniversalRMatrix R) {S : Type*} [Ring S]
    [Algebra k S] (f g h : H →ₐ[k] S) (hfh : ∀ x y, Commute (f x) (h y))
    (hgh : ∀ x y, Commute (g x) (h y)) :
    LinearMap.mul' k S (TensorProduct.map f.toLinearMap
        (((Algebra.TensorProduct.lift g h hgh).comp (Bialgebra.comulAlgHom k H)).toLinearMap) R) =
      LinearMap.mul' k S (TensorProduct.map f.toLinearMap h.toLinearMap R) *
        LinearMap.mul' k S (TensorProduct.map f.toLinearMap g.toLinearMap R) := by
  obtain ⟨s, hs⟩ := exists_sum_tmul R
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] S :=
    LinearMap.mul' k S ∘ₗ TensorProduct.map f.toLinearMap
      (Algebra.TensorProduct.lift g h hgh).toLinearMap
  have e := congrArg F (hR.sum_tmul_comul hs)
  simp only [F, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul, map_mul] at e
  simp only [hs, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [(hgh _ _).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (f i.1), (hfh _ _).eq, mul_assoc]

namespace BraidBeads

/-- The legs on two different strands are multiplicative. -/
theorem legs_mul {ι : Type*} [DecidableEq ι] {p q : ι} (h : p ≠ q) (z z' : H ⊗[k] H) :
    legs k p q (z * z') = legs k p q z * legs k p q z' := by
  have e : ∀ w : H ⊗[k] H, legs k p q w =
      Algebra.TensorProduct.lift (single k p) (single k q) (commute_single h) w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [legs_tmul, Algebra.TensorProduct.lift_tmul]
    | add x y hx hy => simp [hx, hy]
  simp only [e, map_mul]

/-- Legs on four different strands commute. -/
theorem commute_legs {ι : Type*} [DecidableEq ι] {p q r t : ι} (h₁ : p ≠ r) (h₂ : p ≠ t)
    (h₃ : q ≠ r) (h₄ : q ≠ t) (z z' : H ⊗[k] H) :
    Commute (legs k p q z) (legs k r t z') := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | tmul a b =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | tmul a' b' =>
      rw [legs_tmul, legs_tmul]
      exact ((commute_single h₁ _ _).mul_right (commute_single h₂ _ _)).mul_left
        ((commute_single h₃ _ _).mul_right (commute_single h₄ _ _))

@[simp] theorem legs_one {ι : Type*} [DecidableEq ι] (p q : ι) :
    legs k p q (1 : H ⊗[k] H) = 1 := by
  rw [Algebra.TensorProduct.one_def, legs_tmul, map_one, map_one, one_mul]

/-- Names for strands some of which are doubled: a strand keeps the name `first p`, and a doubled
one has a parallel `second p` to its right. -/
structure Doubling (n : ℕ) (κ : Type*) where
  /-- The strand itself, or the left one of its parallels. -/
  first : Fin n → κ
  /-- The right parallel; only used for doubled strands. -/
  second : Fin n → κ
  /-- Whether the strand is doubled. -/
  doubled : Fin n → Bool
  first_injective : Injective first
  second_injOn : Set.InjOn second {p | doubled p = true}
  first_ne_second : ∀ p q, doubled q → first p ≠ second q

namespace Doubling

variable {n : ℕ} {κ : Type*} [DecidableEq κ] (d : Doubling n κ)

variable (k H) in
/-- A bead on a strand, doubled. -/
def bead (p : Fin n) : H →ₐ[k] ⨂[k] _ : κ, H :=
  if h : d.doubled p then
    (Algebra.TensorProduct.lift (single k (d.first p)) (single k (d.second p))
      (commute_single (d.first_ne_second p p h))).comp (Bialgebra.comulAlgHom k H)
  else single k (d.first p)

theorem bead_of_not_doubled {p : Fin n} (h : ¬d.doubled p) :
    d.bead k H p = single k (d.first p) := dif_neg h

theorem bead_of_doubled {p : Fin n} (h : d.doubled p) :
    d.bead k H p = (Algebra.TensorProduct.lift (single k (d.first p)) (single k (d.second p))
      (commute_single (d.first_ne_second p p h))).comp (Bialgebra.comulAlgHom k H) := dif_pos h

/-- A doubled bead commutes with whatever commutes with the beads on both parallels. -/
theorem commute_bead {p : Fin n} {y : ⨂[k] _ : κ, H}
    (h₁ : ∀ a : H, Commute (single k (d.first p) a) y)
    (h₂ : d.doubled p → ∀ a : H, Commute (single k (d.second p) a) y) (a : H) :
    Commute (d.bead k H p a) y := by
  by_cases h : d.doubled p
  · rw [d.bead_of_doubled h, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simpa using (h₁ x).mul_left (h₂ h y)
    | add x y hx hy => simpa using hx.add_left hy
  · rw [d.bead_of_not_doubled h]
    exact h₁ a

/-- Beads on different strands commute after doubling. -/
theorem commute_bead_bead {p q : Fin n} (h : p ≠ q) (a b : H) :
    Commute (d.bead k H p a) (d.bead k H q b) :=
  d.commute_bead (fun a' => (d.commute_bead
      (fun b' => commute_single (fun e => h (d.first_injective e).symm) b' a')
      (fun hq b' => commute_single (d.first_ne_second p q hq).symm b' a') b).symm)
    (fun hp a' => (d.commute_bead
      (fun b' => commute_single (d.first_ne_second q p hp) b' a')
      (fun hq b' => commute_single (fun e => h (d.second_injOn hq hp e).symm) b' a') b).symm) a

/-- A bead off the parallels of a strand commutes with a doubled bead on it. -/
theorem commute_single_bead {q : Fin n} {x : κ} (h₁ : x ≠ d.first q)
    (h₂ : d.doubled q → x ≠ d.second q) (a b : H) : Commute (single k x a) (d.bead k H q b) :=
  (d.commute_bead (fun b' => commute_single h₁.symm b' a)
    (fun hq b' => commute_single (h₂ hq).symm b' a) b).symm

omit [HopfAlgebra k H] [DecidableEq κ] in
private lemma prod_ofFn_mul {M : Type*} [Monoid M] : ∀ {m : ℕ} (x y : Fin m → M),
    (∀ p q, p ≠ q → Commute (y p) (x q)) →
      (List.ofFn (x * y)).prod = (List.ofFn x).prod * (List.ofFn y).prod
  | 0, _, _, _ => by simp
  | m + 1, x, y, h => by
    have ih := prod_ofFn_mul (fun i => x i.succ) (fun i => y i.succ)
      fun p q hpq => h _ _ fun e => hpq (Fin.succ_injective _ e)
    simp only [List.ofFn_succ, List.prod_cons, Pi.mul_apply] at ih ⊢
    change _ * (List.ofFn ((fun i => x i.succ) * fun i => y i.succ)).prod = _
    rw [ih]
    have hc : Commute (y 0) (List.ofFn fun i => x i.succ).prod :=
      Commute.list_prod_right _ _ fun z hz => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
        exact h _ _ (Fin.succ_ne_zero i).symm
    simp only [mul_assoc]
    rw [← mul_assoc (y 0), hc.eq, mul_assoc]

variable (k H) in
/-- The map that doubles the beads. -/
def double : (⨂[k] _ : Fin n, H) →ₐ[k] ⨂[k] _ : κ, H :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebraFin k n (⨂[k] _ : κ, H)).compLinearMap
      fun p => (d.bead k H p).toLinearMap)
    (by simp [List.ofFn_const])
    fun x y => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
        AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul]
      exact prod_ofFn_mul (fun i => d.bead k H i (x i)) (fun i => d.bead k H i (y i))
        fun p q h => d.commute_bead_bead h _ _

theorem double_tprod (f : Fin n → H) :
    d.double k H (PiTensorProduct.tprod k f) = (List.ofFn fun p => d.bead k H p (f p)).prod := by
  simp [double]

@[simp] theorem double_single (p : Fin n) (a : H) :
    d.double k H (single k p a) = d.bead k H p a := by
  rw [single_eq_tprod, double_tprod]
  have h : ∀ {m : ℕ} (g : Fin m → ⨂[k] _ : κ, H) (p : Fin m), (∀ q, q ≠ p → g q = 1) →
      (List.ofFn g).prod = g p := by
    intro m
    induction m with
    | zero => intro g p; exact p.elim0
    | succ m ih =>
      intro g p hg
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ (fun p => ?_) p hg
      · intro hg
        have : (fun i : Fin m => g i.succ) = fun _ => 1 :=
          funext fun i => hg _ (Fin.succ_ne_zero i)
        simp [this, List.ofFn_const]
      · intro hg
        rw [hg 0 (Fin.succ_ne_zero p).symm, one_mul]
        exact ih _ p fun q hq => hg _ fun e => hq (Fin.succ_injective _ e)
  rw [h _ p fun q hq => by simp [Pi.mulSingle_eq_of_ne hq], Pi.mulSingle_eq_same]

theorem double_legs (p q : Fin n) (z : H ⊗[k] H) :
    d.double k H (legs k p q z) = LinearMap.mul' k (⨂[k] _ : κ, H)
      (TensorProduct.map (d.bead k H p).toLinearMap (d.bead k H q).toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [legs_tmul, map_mul, double_single, double_single]
    simp
  | add x y hx hy => simp [hx, hy]

end Doubling

end BraidBeads

end Canon

end
