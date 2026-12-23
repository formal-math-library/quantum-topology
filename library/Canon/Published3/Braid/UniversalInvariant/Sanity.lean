/-
Tests of the universal invariant of braids.
-/
import Canon.Published3.Braid.UniversalInvariant
import Canon.Lemmas.Hopf.RMatrix

/-!
# The universal invariant of braids, tested

The beads of crossings and of short braids are computed. Opposite crossings cancel, and for a
universal R-matrix of a Hopf algebra the invariant depends only on the braid.
-/

namespace Published3.UniversalInvariantSanity

open scoped TensorProduct
open PiTensorProduct _root_.Braid.BraidGroup

universe u v

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}

/-- Two legs on a pure tensor. -/
theorem twoLegs_tmul (i j : Fin n) (a b : A) :
    twoLegs i j (a ⊗ₜ[k] b) = tprod k (Pi.mulSingle i a * Pi.mulSingle j b) := by
  simp [twoLegs]

theorem commute_mulSingle {i j : Fin n} (h : i ≠ j) (a b : A) :
    Commute (Pi.mulSingle i a : Fin n → A) (Pi.mulSingle j b) :=
  Pi.mulSingle_commute (f := fun _ => A) h a b

/-- Two legs in different factors are multiplicative. -/
theorem twoLegs_mul {i j : Fin n} (h : i ≠ j) (s t : A ⊗[k] A) :
    twoLegs i j (s * t) = twoLegs i j s * twoLegs i j t := by
  induction s with
  | zero => simp
  | add s s' hs hs' => simp only [add_mul, map_add, hs, hs']
  | tmul a b =>
    induction t with
    | zero => simp
    | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, twoLegs_tmul, twoLegs_tmul, twoLegs_tmul,
        tprod_mul_tprod, Pi.mulSingle_mul, Pi.mulSingle_mul]
      exact congrArg _ (Commute.mul_mul_mul_comm (commute_mulSingle h c b) _ _)

/-- Elements with legs in disjoint pairs of factors commute. -/
theorem twoLegs_commute {i j l m : Fin n} (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m)
    (s t : A ⊗[k] A) : twoLegs i j s * twoLegs l m t = twoLegs l m t * twoLegs i j s := by
  induction s with
  | zero => simp
  | add s s' hs hs' => simp only [add_mul, mul_add, map_add, hs, hs']
  | tmul a b =>
    induction t with
    | zero => simp
    | add t t' ht ht' => simp only [add_mul, mul_add, map_add, ht, ht']
    | tmul c d =>
      rw [twoLegs_tmul, twoLegs_tmul, tprod_mul_tprod, tprod_mul_tprod]
      exact congrArg _ (((commute_mulSingle hil a c).mul_right (commute_mulSingle him a d)).mul_left
        ((commute_mulSingle hjl b c).mul_right (commute_mulSingle hjm b d))).eq

/-- The tensor power with renumbered factors. -/
noncomputable def renumber (e : Equiv.Perm (Fin n)) : (⨂[k] _ : Fin n, A) →ₗ[k] ⨂[k] _ : Fin n, A :=
  (reindex k (fun _ => A) e).toLinearMap

theorem renumber_tprod (e : Equiv.Perm (Fin n)) (f : Fin n → A) :
    renumber e (tprod k f) = tprod k (f ∘ e.symm) :=
  reindex_tprod e f

/-- Renumbering the factors is multiplicative. -/
theorem renumber_mul (e : Equiv.Perm (Fin n)) (x y : ⨂[k] _ : Fin n, A) :
    renumber e (x * y) = renumber e x * renumber e y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s g =>
      simp only [smul_mul_smul_comm, tprod_mul_tprod, map_smul, renumber_tprod]
      rfl
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]

theorem renumber_renumber (e f : Equiv.Perm (Fin n)) (x : ⨂[k] _ : Fin n, A) :
    renumber e (renumber f x) = renumber (e * f) x :=
  reindex_reindex f e x

theorem renumber_one (x : ⨂[k] _ : Fin n, A) : renumber 1 x = x := by
  change reindex k (fun _ => A) (Equiv.refl (Fin n)) x = x
  rw [reindex_refl]
  rfl

/-- Renumbering moves the legs. -/
theorem renumber_twoLegs (e : Equiv.Perm (Fin n)) (i j : Fin n) (t : A ⊗[k] A) :
    renumber e (twoLegs i j t) = twoLegs (e i) (e j) t := by
  induction t with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  | tmul a b =>
    rw [twoLegs_tmul, twoLegs_tmul, renumber_tprod]
    congr 1
    ext l
    simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]

/-! ### Invariance -/

theorem crossingBeads_true (R : (A ⊗[k] A)ˣ) (i : Fin (n - 1)) :
    crossingBeads R (i, true) =
      twoLegs (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ (R : A ⊗[k] A) := rfl

theorem crossingBeads_false (R : (A ⊗[k] A)ˣ) (i : Fin (n - 1)) :
    crossingBeads R (i, false) =
      twoLegs (⟨i + 1, by omega⟩ : Fin n) ⟨i, by omega⟩ (↑R⁻¹ : A ⊗[k] A) := rfl

theorem braidBeads_cons (R : (A ⊗[k] A)ˣ) (a : Fin (n - 1) × Bool) (w : Braid.Word n) :
    braidBeads R (a :: w) = renumber (adjSwap n a.1) (braidBeads R w) * crossingBeads R a := rfl

theorem renumber_adjSwap_twoLegs (i : Fin (n - 1)) (t : A ⊗[k] A) :
    renumber (adjSwap n i) (twoLegs ⟨i, by omega⟩ ⟨i + 1, by omega⟩ t) =
        twoLegs ⟨i + 1, by omega⟩ ⟨i, by omega⟩ t ∧
      renumber (adjSwap n i) (twoLegs ⟨i + 1, by omega⟩ ⟨i, by omega⟩ t) =
        twoLegs ⟨i, by omega⟩ ⟨i + 1, by omega⟩ t := by
  simp [renumber_twoLegs, adjSwap]

/-- The step of the recursion for a positive crossing, as a permutation of the tensor power. -/
noncomputable def step (R : (A ⊗[k] A)ˣ) (i : Fin (n - 1)) : Equiv.Perm (⨂[k] _ : Fin n, A) where
  toFun x := renumber (adjSwap n i) x * crossingBeads R (i, true)
  invFun x := renumber (adjSwap n i) x * crossingBeads R (i, false)
  left_inv x := by
    have h : adjSwap n i * adjSwap n i = 1 := Equiv.swap_mul_self _ _
    beta_reduce
    rw [renumber_mul, renumber_renumber, h, renumber_one, crossingBeads_true, crossingBeads_false,
      (renumber_adjSwap_twoLegs i _).1, mul_assoc, ← twoLegs_mul (by simp [Fin.ext_iff]),
      Units.mul_inv]
    simp [Algebra.TensorProduct.one_def, twoLegs_tmul, ← one_def]
  right_inv x := by
    have h : adjSwap n i * adjSwap n i = 1 := Equiv.swap_mul_self _ _
    beta_reduce
    rw [renumber_mul, renumber_renumber, h, renumber_one, crossingBeads_true, crossingBeads_false,
      (renumber_adjSwap_twoLegs i _).2, mul_assoc, ← twoLegs_mul (by simp [Fin.ext_iff]),
      Units.inv_mul]
    simp [Algebra.TensorProduct.one_def, twoLegs_tmul, ← one_def]

/-- Two crossings of opposite signs that follow each other cancel. -/
theorem braidBeads_cancel (R : (A ⊗[k] A)ˣ) (i : Fin (n - 1)) (b : Bool) (w : Braid.Word n) :
    braidBeads R ((i, b) :: (i, !b) :: w) = braidBeads R w := by
  cases b
  · exact (step R i).symm_apply_apply _
  · exact (step R i).apply_symm_apply _

theorem commute_singleAlgHom {i j : Fin n} (h : i ≠ j) (a b : A) :
    Commute (singleAlgHom (R := k) (A := fun _ => A) i a) (singleAlgHom (A := fun _ => A) j b) :=
  (commute_mulSingle h a b).tprod

/-- Three legs in different factors. -/
noncomputable def threeLegs {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (A ⊗[k] A) ⊗[k] A →ₐ[k] ⨂[k] _ : Fin n, A :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift (singleAlgHom (A := fun _ => A) i)
      (singleAlgHom (A := fun _ => A) j) (commute_singleAlgHom hij))
    (singleAlgHom (A := fun _ => A) l) fun t c => by
      induction t with
      | zero => simp
      | add s t hs ht => rw [map_add]; exact hs.add_left ht
      | tmul a b =>
        rw [Algebra.TensorProduct.lift_tmul]
        exact (commute_singleAlgHom hil a c).mul_left (commute_singleAlgHom hjl b c)

theorem threeLegs_leg {A : Type v} [Ring A] [HopfAlgebra k A] {i j l : Fin n} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (t : A ⊗[k] A) :
    threeLegs hij hil hjl (Hopf.leg12 k t) = twoLegs i j t ∧
      threeLegs hij hil hjl (Hopf.leg13 k t) = twoLegs i l t ∧
      threeLegs hij hil hjl (Hopf.leg23 k t) = twoLegs j l t := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, and_self]
  | tmul a b => simp [threeLegs, Hopf.leg12, Hopf.leg13, Hopf.leg23, twoLegs]

/-- A universal R-matrix of a Hopf algebra solves the Yang–Baxter equation in the tensor power. -/
theorem twoLegs_yangBaxter {A : Type v} [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}
    (hR : Hopf.IsUniversalRMatrix k R) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    twoLegs i j R * twoLegs i l R * twoLegs j l R =
      twoLegs j l R * twoLegs i l R * twoLegs i j R := by
  obtain ⟨h1, h2, h3⟩ := threeLegs_leg hij hil hjl R
  rw [← h1, ← h2, ← h3, ← map_mul, ← map_mul, hR.yangBaxter, map_mul, map_mul]

/-- For a universal R-matrix the invariant depends only on the braid, not on the word. -/
theorem braidBeads_eq_of_mk_eq {A : Type v} [Ring A] [HopfAlgebra k A] {R : (A ⊗[k] A)ˣ}
    (hR : Hopf.IsUniversalRMatrix k (R : A ⊗[k] A)) {w w' : Braid.Word n}
    (h : mk n (.mk w) = mk n (.mk w')) : braidBeads R w = braidBeads R w' := by
  have step_apply (i : Fin (n - 1)) (x : ⨂[k] _ : Fin n, A) :
      step R i x = renumber (adjSwap n i) x * crossingBeads R (i, true) := rfl
  have fixed (i : Fin (n - 1)) (x : Fin n) (h1 : x.val ≠ i.val) (h2 : x.val ≠ i.val + 1) :
      adjSwap n i x = x :=
    Equiv.swap_apply_of_ne_of_ne (by rwa [Ne, Fin.ext_iff]) (by rwa [Ne, Fin.ext_iff])
  have left (i : Fin (n - 1)) : adjSwap n i ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ :=
    Equiv.swap_apply_left _ _
  have right (i : Fin (n - 1)) : adjSwap n i ⟨i + 1, by omega⟩ = ⟨i, by omega⟩ :=
    Equiv.swap_apply_right _ _
  let φ : _root_.Braid.BraidGroup n →* Equiv.Perm (⨂[k] _ : Fin n, A) :=
    lift (step R)
      (fun i j hij => Equiv.ext fun x => by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        simp only [step_apply, renumber_mul, renumber_renumber, crossingBeads_true,
          renumber_twoLegs]
        rw [adjSwap_comm n i j hij, mul_assoc, mul_assoc, fixed i, fixed i, fixed j, fixed j,
          twoLegs_commute]
        all_goals first | (rw [Ne, Fin.ext_iff]; simp only; omega) | (simp only; omega))
      (fun i j hij => Equiv.ext fun x => by
        have hab : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by simp [Fin.ext_iff]
        have hac : (⟨i, by omega⟩ : Fin n) ≠ ⟨j + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hbc : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨j + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hj : (⟨j, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ := Fin.ext hij.symm
        have h1 : adjSwap n j ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
          fixed j _ (by simp only; omega) (by simp only; omega)
        have h2 : adjSwap n i ⟨j + 1, by omega⟩ = ⟨j + 1, by omega⟩ :=
          fixed i _ (by simp only; omega) (by simp only; omega)
        have h3 := left j
        have h4 := right j
        rw [hj] at h3 h4
        simp only [Equiv.Perm.mul_apply, step_apply, renumber_mul, renumber_renumber,
          crossingBeads_true, renumber_twoLegs, hj, h1, h2, h3, h4, left, right]
        rw [← mul_assoc, ← mul_assoc, adjSwap_braid n i j hij]
        simp only [mul_assoc]
        congr 1
        simpa only [mul_assoc] using (twoLegs_yangBaxter hR hab hac hbc).symm)
  have key (w : Braid.Word n) : braidBeads R w = φ (mk n (.mk w)) 1 := by
    rw [lift_mk, FreeGroup.lift_mk]
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [braidBeads_cons, ih, List.map_cons, List.prod_cons]
      obtain ⟨i, _ | _⟩ := a <;> rfl
  rw [key, key, h]

/-! ### Values -/

/-- The crossings on two strands, for an R-matrix that is a pure tensor. -/
theorem crossingBeads_tmul (R : (A ⊗[k] A)ˣ) {a b a' b' : A} (h : (R : A ⊗[k] A) = a ⊗ₜ b)
    (h' : (↑R⁻¹ : A ⊗[k] A) = a' ⊗ₜ b') :
    crossingBeads (n := 2) R (0, true) = tprod k ![a, b] ∧
      crossingBeads (n := 2) R (0, false) = tprod k ![b', a'] := by
  rw [crossingBeads_true, crossingBeads_false, h, h', twoLegs_tmul, twoLegs_tmul]
  constructor <;> congr 1 <;> ext i <;> fin_cases i <;> simp

/-- The beads of two crossings on three strands: the strand that begins at `0` meets both, the upper
one first. -/
theorem braidBeads_tmul (R : (A ⊗[k] A)ˣ) {a b a' b' : A} (h : (R : A ⊗[k] A) = a ⊗ₜ b)
    (h' : (↑R⁻¹ : A ⊗[k] A) = a' ⊗ₜ b') :
    braidBeads (n := 3) R [(0, true), (1, false)] = tprod k ![b' * a, b, a'] := by
  rw [braidBeads_cons, braidBeads_cons, crossingBeads_true, crossingBeads_false, h, h',
    twoLegs_tmul, twoLegs_tmul]
  change renumber _ (renumber _ (tprod k 1) * _) * _ = _
  rw [renumber_tprod, tprod_mul_tprod, renumber_tprod, tprod_mul_tprod]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  congr 1
  ext i
  fin_cases i <;> simp [adjSwap, h2]

end Published3.UniversalInvariantSanity
