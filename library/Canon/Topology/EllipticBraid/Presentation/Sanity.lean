/-
Tests of the presented elliptic braid group of the torus and of its Hecke quotient.
-/
import Canon.Topology.EllipticBraid.Presentation
import Canon.Lemmas.DAHA.EllipticBraidLattice
import Canon.Lemmas.DAHA.EllipticBraidRescaled
import Canon.Lemmas.FurtherNotions.TorusBraidNeighbours
import Canon.Lemmas.FurtherNotions.TorusBraidSquares
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Tests for the elliptic braid group and the double affine Hecke algebra

* One point: the group is `ℤ × ℤ`, the fundamental group of the torus; no point: trivial.
* The braids act on `n` copies of the lattice `ℤ²`: `X_i` and `Y_i` translate the `i`th copy in
  the two directions and `T_i` exchanges the copies `i` and `i + 1`.
* All printed relations hold: braid relations, `T_i Y_i T_i = Y_{i+1}`, `Ỹ` commutes with `X_i`.
* With `T_i² = 1` added, the relations present `S_n ⋉ ℤ²ⁿ`.
* A representation by Pauli matrices: `T_1²` is not `1` and `X_1`, `Y_2` do not commute; on three
  points `T_1²` and `T_2²` differ.
* The Hecke quotient: its quadratic relation, `T_i² = 1` at `q = t = 1`, the characters, and at
  `q = t = 1` the isomorphism with the group algebra of `S_n ⋉ ℤ²ⁿ`.
* With `T' = q T`, `X'_i = q^(2i) X_i`, `Y'_i = q^(2i) Y_i` the cross relation carries `q`.
-/

noncomputable section

namespace EllipticBraid

namespace PresentationSanity

variable {n : ℕ}

/-- The generator `X_{i+1}` of the group. -/
abbrev x (i : Fin n) : TorusBraidGroup n := TorusBraidGroup.X i

/-- The generator `Y_{i+1}` of the group. -/
abbrev y (i : Fin n) : TorusBraidGroup n := TorusBraidGroup.Y i

/-- The generator `T_{i+1}` of the group. -/
abbrev t (i : Fin (n - 1)) : TorusBraidGroup n := TorusBraidGroup.T i

/-- The image in the group of a relation of the free group. -/
theorem mk_eq_of_mem {a b : FreeGroup (Generator n)}
    (h : TorusBraidGroup.rel a b ∈ TorusBraidGroup.relators n) :
    PresentedGroup.mk (TorusBraidGroup.relators n) a = PresentedGroup.mk _ b := by
  have := PresentedGroup.one_of_mem h
  rwa [TorusBraidGroup.rel, map_mul, map_inv, mul_inv_eq_one] at this

/-- The `X_i` commute. -/
theorem x_mul_x (i j : Fin n) : x i * x j = x j * x i := by
  have h := mk_eq_of_mem (n := n) (Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul] at h
  exact h

/-- The `Y_i` commute. -/
theorem y_mul_y (i j : Fin n) : y i * y j = y j * y i := by
  have h := mk_eq_of_mem (n := n) (Or.inr <| Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i` commutes with the `X_j` of the other points. -/
theorem t_mul_x_comm (i : Fin (n - 1)) (j : Fin n) (h : (j : ℕ) ≠ i) (h' : (j : ℕ) ≠ i + 1) :
    t i * x j = x j * t i := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, h', Or.inl rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i` and `T_j` commute when the indices differ by at least two. -/
theorem t_mul_t_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) : t i * t j = t j * t i := by
  have h := mk_eq_of_mem (n := n) (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i X_i T_i = X_{i+1}`. -/
theorem t_mul_x_mul_t (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) :
    t i * x a * t i = x b := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inl rfl⟩)
  simp only [map_mul] at h
  exact h

/-- The braid relation of neighbouring generators. -/
theorem t_mul_t_mul_t (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    t i * t j * t i = t j * t i * t j := by
  have h := mk_eq_of_mem (n := n) (Or.inr <| Or.inr <| Or.inl ⟨i, j, h, rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i` commutes with the `Y_j` of the other points. -/
theorem t_mul_y_comm (i : Fin (n - 1)) (j : Fin n) (h : (j : ℕ) ≠ i) (h' : (j : ℕ) ≠ i + 1) :
    t i * y j = y j * t i := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, j, h, h', Or.inr rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `T_i Y_i T_i = Y_{i+1}`, as on the page, and not with inverse generators. -/
theorem t_mul_y_mul_t (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) :
    t i * y a * t i = y b := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inr rfl⟩)
  simp only [map_mul] at h
  exact h

/-- `Ỹ = Y_1 ⋯ Y_n` commutes with every `X_i`, for any number of points. -/
theorem prod_y_mul_x (i : Fin n) :
    (List.ofFn fun j => y j).prod * x i = x i * (List.ofFn fun j => y j).prod := by
  have h := mk_eq_of_mem (n := n)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨i, rfl⟩)
  simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def] at h
  exact h

/-- `X_1 Y_2 = Y_2 X_1 T_1²` on two points. -/
theorem x_mul_y_two : x (0 : Fin 2) * y 1 = y 1 * x 0 * t (0 : Fin (2 - 1)) ^ 2 := by
  have h := mk_eq_of_mem (n := 2)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨0, 0, 1, rfl, rfl, rfl, rfl⟩)
  simp only [map_mul] at h
  exact h

/-- The cross relation at all neighbours, for any number of points: `X_i Y_{i+1} = Y_{i+1} X_i T_i²`.
The relations name it for the first two points only. -/
theorem x_mul_y_neighbour (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) : x a * y b = y b * x a * t i ^ 2 :=
  TorusBraidGroup.x_mul_y_neighbour i a b ha hb

/-! ### One point and no point -/

/-- Without points the group is trivial. -/
theorem subsingleton_zero : Subsingleton (TorusBraidGroup 0) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ a : TorusBraidGroup 0, a = 1 := fun a => by
    have : a ∈ (⊥ : Subgroup (TorusBraidGroup 0)) :=
      PresentedGroup.generated_by _ ⊥ (fun g => g.elim Fin.elim0 (Sum.elim Fin.elim0 Fin.elim0)) a
    simpa using this
  rw [h a, h b]

/-- One point: `X_1` and `Y_1` commute. -/
theorem x_mul_y_one : x (0 : Fin 1) * y 0 = y 0 * x 0 := by
  have h := mk_eq_of_mem (n := 1)
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨0, rfl⟩)
  simp only [map_mul, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
  exact h.symm

/-- Translations of the plane as images of the generators for one point. -/
def onePointFun : Generator 1 → Multiplicative (ℤ × ℤ) :=
  Sum.elim (fun _ => Multiplicative.ofAdd (1, 0))
    (Sum.elim (fun _ => Multiplicative.ofAdd (0, 1)) Fin.elim0)

/-- The one-point group maps to the lattice. -/
def onePointHom : TorusBraidGroup 1 →* Multiplicative (ℤ × ℤ) :=
  PresentedGroup.toGroup (f := onePointFun) <| by
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, -⟩ | ⟨i, rfl⟩)
    all_goals first
      | exact i.elim0
      | simp only [TorusBraidGroup.rel, map_mul, map_inv]; rw [mul_inv_eq_one, mul_comm]

/-- The braid group of one point on the torus is the fundamental group `ℤ × ℤ` of the torus. -/
theorem nonempty_mulEquiv_one : Nonempty (TorusBraidGroup 1 ≃* Multiplicative (ℤ × ℤ)) := by
  let g : Multiplicative (ℤ × ℤ) →* TorusBraidGroup 1 :=
    { toFun := fun p => x 0 ^ p.toAdd.1 * y 0 ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p p' => by
        have hc : Commute (y (0 : Fin 1)) (x 0) := x_mul_y_one.symm
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc (x 0 ^ p.toAdd.1), ← mul_assoc (x 0 ^ p'.toAdd.1),
          ← ((hc.zpow_zpow p.toAdd.2 p'.toAdd.1).eq)]
        simp only [mul_assoc] }
  refine ⟨MonoidHom.toMulEquiv onePointHom g ?_ ?_⟩
  · refine PresentedGroup.ext ?_
    rintro (i | i | i)
    · simp [g, onePointHom, onePointFun, Subsingleton.elim i 0]
    · simp [g, onePointHom, onePointFun, Subsingleton.elim i 0]
    · exact i.elim0
  · refine MonoidHom.ext fun p => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
    simp [g, onePointHom, onePointFun, ← ofAdd_zsmul, ← ofAdd_add]

/-! ### The action on copies of the lattice -/

/-- The translation of the `i`th copy of `ℤ²` by `v`. -/
def shift (i : Fin n) (v : ℤ × ℤ) : Equiv.Perm (Fin n × (ℤ × ℤ)) where
  toFun p := (p.1, if p.1 = i then p.2 + v else p.2)
  invFun p := (p.1, if p.1 = i then p.2 - v else p.2)
  left_inv p := Prod.ext rfl (by dsimp only; split_ifs <;> abel)
  right_inv p := Prod.ext rfl (by dsimp only; split_ifs <;> abel)

/-- Translations of the copies commute. -/
theorem commute_shift (i j : Fin n) (v w : ℤ × ℤ) : Commute (shift i v) (shift j w) := by
  refine Equiv.ext fun ⟨a, p⟩ => Prod.ext rfl ?_
  simp only [shift, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
  split_ifs <;> abel

/-- The exchange of two copies. -/
def exch (a b : Fin n) : Equiv.Perm (Fin n × (ℤ × ℤ)) :=
  Equiv.prodCongr (Equiv.swap a b) (Equiv.refl _)

/-- An exchange carries a translation to the translation of the exchanged copy. -/
theorem exch_mul_shift (a b i : Fin n) (v : ℤ × ℤ) :
    exch a b * shift i v * exch a b = shift (Equiv.swap a b i) v := by
  refine Equiv.ext fun ⟨c, p⟩ => ?_
  simp [exch, shift, Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff]

/-- The images of the generators: translations and exchanges of neighbours. -/
def latticeFun (n : ℕ) : Generator n → Equiv.Perm (Fin n × (ℤ × ℤ)) :=
  Sum.elim (fun i => shift i (1, 0))
    (Sum.elim (fun i => shift i (0, 1))
      fun i => exch ⟨i, by omega⟩ ⟨i + 1, by omega⟩)

/-- The action of the braids on `n` copies of the lattice. -/
def latticeHom (n : ℕ) : TorusBraidGroup n →* Equiv.Perm (Fin n × (ℤ × ℤ)) :=
  PresentedGroup.toGroup (f := latticeFun n) <| by
    have hsq : ∀ a b : Fin n, exch a b * exch a b = 1 := fun a b => by
      refine Equiv.ext fun ⟨c, p⟩ => ?_
      simp [exch, Equiv.Perm.mul_apply]
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals
      simp only [TorusBraidGroup.rel, map_mul, map_pow, map_inv, map_list_prod, List.map_ofFn,
        Function.comp_def, TorusBraidGroup.gen, FreeGroup.lift_apply_of, latticeFun,
        Sum.elim_inl, Sum.elim_inr]
      rw [mul_inv_eq_one]
    · exact (commute_shift i j _ _).eq
    · exact (commute_shift i j _ _).eq
    · refine Equiv.ext fun ⟨c, p⟩ => Prod.ext (Fin.ext ?_) rfl
      simp only [exch, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Equiv.swap_apply_def]
      grind
    · refine Equiv.ext fun ⟨c, p⟩ => Prod.ext (Fin.ext ?_) rfl
      simp only [exch, Equiv.Perm.mul_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Equiv.swap_apply_def]
      grind
    · refine eq_mul_of_mul_inv_eq ?_
      rw [show (exch (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩)⁻¹ = exch _ _ from
        inv_eq_of_mul_eq_one_right (hsq _ _), exch_mul_shift,
        Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff] using h1)
          (by simpa [Fin.ext_iff] using h2)]
    · refine eq_mul_of_mul_inv_eq ?_
      rw [show (exch (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩)⁻¹ = exch _ _ from
        inv_eq_of_mul_eq_one_right (hsq _ _), exch_mul_shift,
        Equiv.swap_apply_of_ne_of_ne (by simpa [Fin.ext_iff] using h1)
          (by simpa [Fin.ext_iff] using h2)]
    · rw [exch_mul_shift, show a = ⟨i, by omega⟩ from Fin.ext ha, Equiv.swap_apply_left]
      exact congrArg (shift · _) (Fin.ext hb.symm)
    · rw [exch_mul_shift, show a = ⟨i, by omega⟩ from Fin.ext ha, Equiv.swap_apply_left]
      exact congrArg (shift · _) (Fin.ext hb.symm)
    · rw [pow_two, hsq, mul_one]
      exact (commute_shift a b _ _).eq
    · refine (Commute.list_prod_left _ _ fun g hg => ?_).eq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
      exact commute_shift j i _ _

/-- `X_i` is sent to the translation of the `i`th copy in the first direction. -/
theorem latticeHom_x (i : Fin n) : latticeHom n (x i) = shift i (1, 0) := by
  simp [latticeHom, latticeFun]

/-- `Y_i` is sent to the translation of the `i`th copy in the second direction. -/
theorem latticeHom_y (i : Fin n) : latticeHom n (y i) = shift i (0, 1) := by
  simp [latticeHom, latticeFun]

/-- The `X_i` are distinct, and differ from every `Y_j`. -/
theorem x_injective_ne_y :
    Function.Injective (x : Fin n → TorusBraidGroup n) ∧ ∀ i j : Fin n, x i ≠ y j := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;>
  · have h' := congrArg (fun g : Equiv.Perm (Fin n × (ℤ × ℤ)) => g (i, 0)) (congrArg (latticeHom n) h)
    simp only [latticeHom_x, latticeHom_y, shift, Equiv.coe_fn_mk, if_pos] at h'
    split_ifs at h' <;> simp_all

/-- The braids permute the points: some homomorphism to the symmetric group sends `T_1`, `T_2` to
the neighbouring transpositions. -/
theorem exists_perm_three : ∃ ρ : TorusBraidGroup 3 →* Equiv.Perm (Fin 3),
    ρ (t (0 : Fin (3 - 1))) = Equiv.swap 0 1 ∧ ρ (t (1 : Fin (3 - 1))) = Equiv.swap 1 2 ∧
      ∀ i, ρ (x i) = 1 ∧ ρ (y i) = 1 := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim (fun _ : Fin 3 => (1 : Equiv.Perm (Fin 3)))
    (Sum.elim (fun _ : Fin 3 => 1) ![Equiv.swap 0 1, Equiv.swap 1 2])) ?_, ?_, ?_, ?_⟩
  · rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals
      fin_cases i <;> (try fin_cases j) <;>
        simp_all [TorusBraidGroup.rel, map_mul,
          Equiv.swap_inv] <;> decide
  all_goals simp

/-- `T_1` does not commute with `X_1` on two points. -/
theorem t_mul_x_ne : t (0 : Fin (2 - 1)) * x (0 : Fin 2) ≠ x 0 * t (0 : Fin (2 - 1)) := by
  intro h
  have h' := congrArg (fun g : Equiv.Perm (Fin 2 × (ℤ × ℤ)) => g ((0 : Fin 2), (0 : ℤ × ℤ)))
    (congrArg (latticeHom 2) h)
  simp [latticeHom, latticeFun, shift, exch] at h'

/-- The relators together with the squares of the `T_i` present `S_n ⋉ ℤ²ⁿ`: `X_i` and `Y_i` are the
two translations of the `i`th copy of `ℤ²`, and `T_i` exchanges the copies `i` and `i + 1`. -/
theorem exists_mulEquiv_of_relators (n : ℕ) :
    ∃ e : PresentedGroup (TorusBraidGroup.relators n ∪
          Set.range fun i => FreeGroup.of (Generator.T i) ^ 2) ≃*
        (Fin n → Multiplicative (ℤ × ℤ)) ⋊[mulAutArrow] Equiv.Perm (Fin n),
      (∀ i, e (.of (Generator.X i)) =
        SemidirectProduct.inl (Pi.mulSingle i (Multiplicative.ofAdd (1, 0)))) ∧
      (∀ i, e (.of (Generator.Y i)) =
        SemidirectProduct.inl (Pi.mulSingle i (Multiplicative.ofAdd (0, 1)))) ∧
      ∀ i : Fin (n - 1), e (.of (Generator.T i)) =
        SemidirectProduct.inr (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :=
  LatticeGroup.exists_mulEquiv n

/-! ### Pauli matrices -/

/-- An invertible matrix from an inverse given with it. -/
def unitOf (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) (h : A * B = 1) (h' : B * A = 1) :
    (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ :=
  ⟨A, B, h, h'⟩

/-- The Pauli images for two points: `X_i = ±σ_x`, `Y_i = ±σ_z`, and `T_1` the scalar `2 = √-1`
of the field with five elements. -/
def pauliFun : Generator 2 → (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ :=
  Sum.elim
    ![unitOf !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide) (by decide),
      unitOf !![0, 4; 4, 0] !![0, 4; 4, 0] (by decide) (by decide)]
    (Sum.elim
      ![unitOf !![1, 0; 0, 4] !![1, 0; 0, 4] (by decide) (by decide),
        unitOf !![4, 0; 0, 1] !![4, 0; 0, 1] (by decide) (by decide)]
      ![unitOf !![2, 0; 0, 2] !![3, 0; 0, 3] (by decide) (by decide)])

/-- The Pauli representation of the braid group of two points on the torus. -/
def pauliHom : TorusBraidGroup 2 →* (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ :=
  PresentedGroup.toGroup (f := pauliFun) <| by
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals
      fin_cases i
      all_goals
        try fin_cases j
        all_goals
          try fin_cases a
          all_goals
            try fin_cases b
            all_goals
              simp_all [TorusBraidGroup.rel, map_mul, pauliFun,
                Units.ext_iff, unitOf] <;> decide

/-- A pure braid is seen: `T_1² ≠ 1`. -/
theorem t_sq_ne_one : t (0 : Fin (2 - 1)) ^ 2 ≠ (1 : TorusBraidGroup 2) := by
  intro h
  have h' := congrArg (fun g => (pauliHom g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
  simp [pauliHom, pauliFun, unitOf, pow_two] at h'
  exact absurd h' (by decide)

/-- The two cycles of different points do not commute: `X_1 Y_2 ≠ Y_2 X_1`. -/
theorem x_mul_y_ne : x (0 : Fin 2) * y 1 ≠ y 1 * x 0 := by
  intro h
  have h' := congrArg (fun g => (pauliHom g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h
  simp [pauliHom, pauliFun, unitOf] at h'
  exact absurd h' (by decide)

/-- On three points the squares of the two exchanges differ, `T_1² ≠ T_2²`, so that the cross
relation of `X_1` and `Y_2` holds with the exchange of the first two points alone. -/
theorem t_sq_ne_t_sq : t (0 : Fin (3 - 1)) ^ 2 ≠ t (1 : Fin (3 - 1)) ^ 2 :=
  FurtherNotions.TorusBraidSquares.t_sq_ne_t_sq

/-! ### The Hecke quotient -/

section DAHA

variable (k : Type*) [CommRing k]

/-- The quadratic relation of `T_i` in the algebra. -/
theorem quadratic (q p : kˣ) (i : Fin (n - 1)) :
    (DAHA.ofGroup k n q p (t i) - algebraMap k _ ((q⁻¹ * p : kˣ) : k)) *
      (DAHA.ofGroup k n q p (t i) + algebraMap k _ ((q⁻¹ * p⁻¹ : kˣ) : k)) = 0 := by
  have h := RingQuot.mkAlgHom_rel k (s := DAHA.Rel k n q p) ⟨i, rfl, rfl⟩
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero] at h
  exact h

/-- At `q = t = 1` every `T_i` is an involution, as in the group algebra of `S_n ⋉ ℤ^{2n}`. -/
theorem ofGroup_t_sq_one (i : Fin (n - 1)) :
    DAHA.ofGroup k n 1 1 (t i) * DAHA.ofGroup k n 1 1 (t i) = 1 := by
  have h := quadratic k (n := n) 1 1 i
  simp only [mul_one, inv_one, Units.val_one, map_one, sub_mul, mul_add, one_mul] at h
  refine sub_eq_zero.1 (Eq.trans ?_ h)
  abel

/-- A character of the braids with `T_i ↦ c` for an involution `c`, and the cycles `↦ 1`. -/
def signHom (n : ℕ) (c : k) (hc : c * c = 1) : TorusBraidGroup n →* kˣ :=
  PresentedGroup.toGroup (f := Sum.elim (fun _ : Fin n => (1 : kˣ))
    (Sum.elim (fun _ : Fin n => 1) fun _ : Fin (n - 1) => ⟨c, c, hc, hc⟩)) <| by
    have hu : (⟨c, c, hc, hc⟩ : kˣ) * ⟨c, c, hc, hc⟩ = 1 := Units.ext hc
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals simp [TorusBraidGroup.rel, map_list_prod, Function.comp_def, pow_two, hu]

/-- A braid character with scalar `T_i ↦ c` gives a character of the algebra as soon as `c` is a
root of the quadratic polynomial. -/
theorem exists_character (n : ℕ) (q p : kˣ) (c : k) (hc : c * c = 1)
    (h : (c - ((q⁻¹ * p : kˣ) : k)) * (c + ((q⁻¹ * p⁻¹ : kˣ) : k)) = 0) :
    ∃ φ : DAHA k n q p →ₐ[k] k, ∀ i : Fin (n - 1), φ (DAHA.ofGroup k n q p (t i)) = c := by
  let ρ : TorusBraidGroup n →* k := (Units.coeHom k).comp (signHom k n c hc)
  have hρ : ∀ i : Fin (n - 1), ρ (t i) = c := fun i => by simp [ρ, signHom]
  let f := MonoidAlgebra.lift k k (TorusBraidGroup n) ρ
  have hf : ∀ i : Fin (n - 1), f (DAHA.t k n i) = c := fun i => by
    simpa [f, DAHA.t] using hρ i
  refine ⟨RingQuot.liftAlgHom k ⟨f, fun u v ⟨i, hu, hv⟩ => ?_⟩, fun i => ?_⟩
  · rw [hu, hv, map_zero, map_mul, map_sub, map_add, AlgHom.commutes, AlgHom.commutes, hf]
    exact h
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ f _ (DAHA.t k n i)).trans (hf i)

/-- For `q = t` there is the trivial character `T_i ↦ 1`; in particular the algebra is not zero
over a non-trivial ring, for any number of points. -/
theorem exists_trivial_character (n : ℕ) (p : kˣ) :
    ∃ φ : DAHA k n p p →ₐ[k] k, ∀ i : Fin (n - 1), φ (DAHA.ofGroup k n p p (t i)) = 1 :=
  exists_character k n p p 1 (mul_one 1) (by simp)

/-- At `q = t = 1` there is the sign character `T_i ↦ -1`. -/
theorem exists_sign_character (n : ℕ) :
    ∃ φ : DAHA k n 1 1 →ₐ[k] k, ∀ i : Fin (n - 1), φ (DAHA.ofGroup k n 1 1 (t i)) = -1 :=
  exists_character k n 1 1 (-1) (by simp) (by simp)

/-- For `q = t⁻¹` the sign `T_i ↦ -1` is a character: `-q⁻¹ t⁻¹ = -1` is the second root. -/
theorem exists_sign_character_inv (n : ℕ) (p : kˣ) :
    ∃ φ : DAHA k n p⁻¹ p →ₐ[k] k, ∀ i : Fin (n - 1),
      φ (DAHA.ofGroup k n p⁻¹ p (t i)) = -1 :=
  exists_character k n p⁻¹ p (-1) (by simp) (by simp)

/-- At `q = t = 1` the algebra maps onto the translations and exchanges of the copies of the
lattice, as the group algebra of `S_n ⋉ ℤ²ⁿ` does. -/
theorem exists_lattice_hom (n : ℕ) :
    ∃ φ : DAHA k n 1 1 →ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin n × (ℤ × ℤ))),
      ∀ g, φ (DAHA.ofGroup k n 1 1 g) = MonoidAlgebra.of k _ (latticeHom n g) := by
  let ρ : TorusBraidGroup n →* MonoidAlgebra k (Equiv.Perm (Fin n × (ℤ × ℤ))) :=
    (MonoidAlgebra.of k _).comp (latticeHom n)
  let f := MonoidAlgebra.lift k _ (TorusBraidGroup n) ρ
  have hf : ∀ g, f (MonoidAlgebra.of k _ g) = ρ g := fun g => by simp [f]
  refine ⟨RingQuot.liftAlgHom k ⟨f, fun u v ⟨i, hu, hv⟩ => ?_⟩, fun g => ?_⟩
  · have ht : latticeHom n (t i) * latticeHom n (t i) = 1 := by
      refine Equiv.ext fun ⟨c, p⟩ => ?_
      simp [latticeHom, latticeFun, exch, Equiv.Perm.mul_apply]
    have hsq : f (DAHA.t k n i) * f (DAHA.t k n i) = 1 := by
      rw [DAHA.t, hf, ← map_mul]
      change MonoidAlgebra.of k _ (latticeHom n (t i * t i)) = 1
      rw [map_mul, ht, map_one]
    rw [hu, hv, map_zero, map_mul, map_sub, map_add, AlgHom.commutes, AlgHom.commutes]
    simp only [mul_one, inv_one, Units.val_one, map_one, sub_mul, mul_add, one_mul, hsq]
    abel
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ f _ (MonoidAlgebra.of k _ g)).trans (hf g)

/-- At `q = t = 1` the algebra is the group algebra of `S_n ⋉ ℤ²ⁿ`: `X_i` and `Y_i` are the two
translations of the `i`th copy of `ℤ²`, and `T_i` exchanges the copies `i` and `i + 1`. -/
theorem exists_algEquiv_one (n : ℕ) :
    ∃ e : DAHA k n 1 1 ≃ₐ[k] MonoidAlgebra k
        ((Fin n → Multiplicative (ℤ × ℤ)) ⋊[mulAutArrow] Equiv.Perm (Fin n)),
      (∀ i, e (DAHA.ofGroup k n 1 1 (TorusBraidGroup.X i)) = MonoidAlgebra.of k _
        (SemidirectProduct.inl (Pi.mulSingle i (Multiplicative.ofAdd (1, 0))))) ∧
      (∀ i, e (DAHA.ofGroup k n 1 1 (TorusBraidGroup.Y i)) = MonoidAlgebra.of k _
        (SemidirectProduct.inl (Pi.mulSingle i (Multiplicative.ofAdd (0, 1))))) ∧
      ∀ i : Fin (n - 1), e (DAHA.ofGroup k n 1 1 (TorusBraidGroup.T i)) = MonoidAlgebra.of k _
        (SemidirectProduct.inr (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩)) :=
  LatticeGroup.exists_algEquiv k n

/-- The powers of the image of `X_i` in the algebra at `q = t = 1` are distinct, so the quadratic
relation is imposed on the `T_i` alone. -/
theorem ofGroup_x_pow_injective [Nontrivial k] (i : Fin n) :
    Function.Injective fun m : ℕ => DAHA.ofGroup k n 1 1 (x i) ^ m := by
  obtain ⟨φ, hφ⟩ := exists_lattice_hom k n
  intro a b h
  have h' := congrArg φ h
  simp only [map_pow, hφ] at h'
  rw [← map_pow (MonoidAlgebra.of k (Equiv.Perm (Fin n × (ℤ × ℤ)))),
    ← map_pow (MonoidAlgebra.of k (Equiv.Perm (Fin n × (ℤ × ℤ))))] at h'
  have h'' := MonoidAlgebra.of_injective h'
  have key : ∀ m : ℕ, (latticeHom n (x i) ^ m) (i, (0, 0)) = (i, ((m : ℤ), (0 : ℤ))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, latticeHom_x]; simp [shift]
  have := congrArg (fun g : Equiv.Perm (Fin n × (ℤ × ℤ)) => g (i, (0, 0))) h''
  rw [key, key] at this
  simpa using this

/-- Over the rationals with `q = 1`, `t = 2` no character sends `T_1` to `1`. -/
theorem not_exists_character_two :
    ¬ ∃ φ : DAHA ℚ 2 1 (Units.mk0 2 two_ne_zero) →ₐ[ℚ] ℚ,
      φ (DAHA.ofGroup ℚ 2 1 (Units.mk0 2 two_ne_zero) (t (0 : Fin (2 - 1)))) = 1 := by
  rintro ⟨φ, hφ⟩
  have h := congrArg φ (quadratic ℚ (n := 2) 1 (Units.mk0 2 two_ne_zero) (0 : Fin (2 - 1)))
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, hφ] at h
  norm_num at h

end DAHA

/-- Over the field with five elements, at `q = 3` and `t = 1`, the Pauli matrices give a
representation of the algebra: `2 = q⁻¹ t` is the first root. -/
theorem exists_pauli_rep :
    ∃ φ : DAHA (ZMod 5) 2 ⟨3, 2, by decide, by decide⟩ 1 →ₐ[ZMod 5]
        Matrix (Fin 2) (Fin 2) (ZMod 5),
      φ (DAHA.ofGroup (ZMod 5) 2 ⟨3, 2, by decide, by decide⟩ 1 (t (0 : Fin (2 - 1)))) =
        !![2, 0; 0, 2] := by
  let ρ : TorusBraidGroup 2 →* Matrix (Fin 2) (Fin 2) (ZMod 5) := (Units.coeHom _).comp pauliHom
  let f := MonoidAlgebra.lift (ZMod 5) _ (TorusBraidGroup 2) ρ
  have hf : ∀ g, f (MonoidAlgebra.of (ZMod 5) _ g) = ρ g := fun g => by simp [f]
  refine ⟨RingQuot.liftAlgHom (ZMod 5) ⟨f, fun u v ⟨i, hu, hv⟩ => ?_⟩, ?_⟩
  · have ht : f (DAHA.t (ZMod 5) 2 i) = !![2, 0; 0, 2] := by
      obtain rfl : i = (0 : Fin (2 - 1)) := Fin.ext (by omega)
      rw [DAHA.t, hf]
      simp [ρ, pauliHom, pauliFun, unitOf]
    rw [hu, hv, map_zero, map_mul, map_sub, map_add, AlgHom.commutes, AlgHom.commutes, ht,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp
    decide
  · refine ((RingQuot.liftAlgHom_mkAlgHom_apply _ f _ (MonoidAlgebra.of (ZMod 5) _ _)).trans
      (hf _)).trans ?_
    simp [ρ, pauliHom, pauliFun, unitOf]

/-- An invertible matrix mod three from an inverse given with it. -/
def unitOf₃ (A B : Matrix (Fin 2) (Fin 2) (ZMod 3)) (h : A * B = 1) (h' : B * A = 1) :
    (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ :=
  ⟨A, B, h, h'⟩

/-- A representation mod three in which `T_1²` has order three: the sign of its exponent in
`X_1 Y_2 = Y_2 X_1 T_1²` is seen. -/
theorem exists_triangular_rep :
    ∃ ρ : TorusBraidGroup 2 →* (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ,
      (ρ (t (0 : Fin (2 - 1))) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 0, 1] ∧
      (ρ (x (0 : Fin 2)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![2, 0; 0, 1] ∧
      (ρ (y (0 : Fin 2)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 2; 0, 1] := by
  refine ⟨PresentedGroup.toGroup (f := Sum.elim
    ![unitOf₃ !![2, 0; 0, 1] !![2, 0; 0, 1] (by decide) (by decide),
      unitOf₃ !![2, 0; 0, 1] !![2, 0; 0, 1] (by decide) (by decide)]
    (Sum.elim
      ![unitOf₃ !![1, 2; 0, 1] !![1, 1; 0, 1] (by decide) (by decide),
        unitOf₃ !![1, 1; 0, 1] !![1, 2; 0, 1] (by decide) (by decide)]
      ![unitOf₃ !![1, 1; 0, 1] !![1, 2; 0, 1] (by decide) (by decide)])) ?_, ?_, ?_, ?_⟩
  · rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, h1, h2, rfl | rfl⟩ | ⟨i, a, b, ha, hb, rfl | rfl⟩ | ⟨i, a, b, hi, ha, hb, rfl⟩ |
      ⟨i, rfl⟩)
    all_goals
      fin_cases i
      all_goals
        try fin_cases j
        all_goals
          try fin_cases a
          all_goals
            try fin_cases b
            all_goals
              simp_all [TorusBraidGroup.rel, map_mul, Units.ext_iff, unitOf₃] <;> decide
  all_goals simp [unitOf₃]

/-- The parameter `q` of the quadratic relation is that of a `q`-dependent cross relation: for
`T' = q T`, `X'_i = q^(2i) X_i`, `Y'_i = q^(2i) Y_i` one has `(T' - t)(T' + t⁻¹) = 0` and
`X'_0 Y'_1 = q⁻² Y'_1 X'_0 T'²`. -/
theorem rescaled_cross_relation {k : Type*} [CommRing k] (q t : kˣ) :
    let T := (q : k) • DAHA.ofGroup k 2 q t (TorusBraidGroup.T 0)
    let x := DAHA.ofGroup k 2 q t (TorusBraidGroup.X 0)
    let y := (q : k) ^ 2 • DAHA.ofGroup k 2 q t (TorusBraidGroup.Y 1)
    (T - algebraMap k _ (t : k)) * (T + algebraMap k _ ((t⁻¹ : kˣ) : k)) = 0 ∧
      x * y = (((q ^ 2)⁻¹ : kˣ) : k) • (y * x * (T * T)) := by
  intro T x y
  obtain ⟨h₁, -, -, h₄⟩ := DAHA.rescaled_relations (n := 2) q t 0 0 1 rfl rfl
  exact ⟨h₁, by simpa [T, x, y] using h₄ rfl⟩

end PresentationSanity

end EllipticBraid

end
