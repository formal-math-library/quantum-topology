/-
Tests for the root datum of a connected reductive group.
-/
import Mathlib
import Canon.QuantumGroup.ReductiveDatum
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum

/-!
# Tests for `QuantumGroup.ReductiveDatum`

* General properties: `⟨α_i, α_i^∨⟩ = 2`, `⟨α_j, α_i^∨⟩ ≤ 0` for `i ≠ j`; the simple roots are
  linearly independent, so there are at most as many as the rank of the weight lattice; the
  simple roots are pairwise distinct and so are the simple coroots; the simple reflections are
  involutions that negate their root; the pairing `B(α_j, α_i) = d i * a i j` is symmetric.
* The data of `SL₂`, `PGL₂`, `GL₂`, of a torus, and, for every normalised Cartan datum of finite
  type, of the simply connected group (weights in fundamental coordinates) and of the adjoint
  group (weights in the root lattice); for type `B₂` the values of the pairings, which tell the
  Cartan matrix from its transpose, and of the coweights of the `K_i`.
* In rank one on the lattice `ℤ` the simple root and coroot multiply to `2`: the datum is that of
  `SL₂` or of `PGL₂`, up to the sign of the root.
* The symmetrizers are no choice: two root data with the same Cartan matrix, that is, with the
  same pairings of the simple roots and coroots, have the same Cartan datum.
* The data of `SL₃` and `GL₃`, with the centre of order three of `SL₃`.
* The Langlands dual, on the coweight lattice, with roots and coroots exchanged: its Cartan
  datum is determined, the double dual is the datum itself, `SL₂` and `PGL₂` are dual, the dual
  of a simply connected datum is adjoint, and type `B₂` is dual to type `C₂`.
* The reductive data are the finite reduced root data of Mathlib with a base: each datum gives one
  with its simple roots and coroots, and each of these comes from exactly one datum.
* Non-examples: the simple root `1` with the simple coroot `1`; two simple roots in a lattice of
  rank one; the affine Cartan datum `A₁⁽¹⁾`; the Cartan datum of `A₁` with symmetrizer `2`.
-/

namespace QuantumGroup

namespace ReductiveDatum

open CartanDatum

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- `⟨α_i, α_i^∨⟩ = 2`. -/
theorem coroot_root_self (i : I) : G.coroot i (G.root i) = 2 := by
  rw [G.coroot_root, G.cartan.cartan_diag]

/-- `⟨α_j, α_i^∨⟩ ≤ 0` for `i ≠ j`. -/
theorem coroot_root_nonpos {i j : I} (h : i ≠ j) : G.coroot i (G.root j) ≤ 0 := by
  rw [G.coroot_root]
  exact G.cartan.cartan_nonpos i j h

/-- The pairing `B(α_j, α_i) = d i * a i j` of two simple roots is symmetric. -/
theorem rootPairing_root_comm (i j : I) :
    G.rootPairing i (G.root j) = G.rootPairing j (G.root i) := by
  rw [G.rootPairing_root, G.rootPairing_root, G.cartan.symm]

/-- `B(α_i, α_i) = 2 d i`, the square length of the simple root. -/
theorem rootPairing_root_self (i : I) : G.rootPairing i (G.root i) = 2 * G.cartan.d i := by
  rw [G.rootPairing_root, G.cartan.cartan_diag, mul_comm]

/-- A combination of the simple roots vanishes only when all its coefficients do. -/
theorem eq_zero_of_sum_smul_root_eq_zero (c : I → ℤ) (h : ∑ j, c j • G.root j = 0) : c = 0 := by
  apply G.isFiniteType.toWeight_injective
  funext i
  rw [CartanDatum.toWeight_apply, CartanDatum.toWeight_zero, Pi.zero_apply]
  have h2 := congrArg (G.coroot i) h
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, G.coroot_root, smul_eq_mul]

/-- The simple roots are linearly independent. -/
theorem linearIndependent_root : LinearIndependent ℤ G.root :=
  Fintype.linearIndependent_iff.mpr fun c h i =>
    congrFun (G.eq_zero_of_sum_smul_root_eq_zero c h) i

include G in
/-- There are at most as many simple roots as the rank of the weight lattice. -/
theorem card_le_finrank : Fintype.card I ≤ Module.finrank ℤ Λ :=
  LinearIndependent.fintype_card_le_finrank G.linearIndependent_root

/-- Distinct indices have distinct simple roots. -/
theorem root_injective : Function.Injective G.root :=
  G.linearIndependent_root.injective

/-- No simple root is zero. -/
theorem root_ne_zero (i : I) : G.root i ≠ 0 :=
  G.linearIndependent_root.ne_zero i

/-- Distinct indices have distinct simple coroots. -/
theorem coroot_injective : Function.Injective G.coroot := by
  intro i j h
  by_contra hij
  have h1 := G.coroot_root_self i
  have h2 := G.coroot_root_nonpos (Ne.symm hij)
  rw [h] at h1
  omega

/-- The simple reflection `s_i x = x - ⟨x, α_i^∨⟩ α_i` of the weight lattice negates `α_i`. -/
theorem reflection_root (i : I) :
    G.root i - G.coroot i (G.root i) • G.root i = -G.root i := by
  rw [G.coroot_root_self, two_smul]
  abel

/-- The simple reflection `s_i x = x - ⟨x, α_i^∨⟩ α_i` of the weight lattice is an involution. -/
theorem reflection_reflection (i : I) (x : Λ) :
    (x - G.coroot i x • G.root i) - G.coroot i (x - G.coroot i x • G.root i) • G.root i = x := by
  rw [map_sub, map_zsmul, G.coroot_root_self, smul_eq_mul, sub_smul, mul_smul, two_smul,
    smul_add]
  abel

/-- The simple reflection `s_i` preserves the pairing with the reflected coweight
`μ - ⟨α_i, μ⟩ α_i^∨`. -/
theorem reflection_pairing (i : I) (x : Λ) (μ : Λ →+ ℤ) :
    (μ - μ (G.root i) • G.coroot i) (x - G.coroot i x • G.root i) = μ x := by
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, map_sub, map_zsmul,
    G.coroot_root_self, smul_eq_mul]
  ring

/-- In the lattice data of the quantum group, the coweight of `K_i` pairs with the simple root
`α_j` to `d i * a i j`, the entry `α_i · α_j` of the symmetrised Cartan matrix. -/
theorem latticeDatum_pairing_root (i j : I) :
    G.latticeDatum.pairing j (G.latticeDatum.root i) =
      (G.cartan.d i : ℤ) * G.cartan.cartan i j :=
  G.latticeDatum.pairing_root i j

/-- The coweight of `K_i` in the lattice data is the pairing `B(·, α_i)`. -/
theorem latticeDatum_root_eq_rootPairing (i : I) : G.latticeDatum.root i = G.rootPairing i :=
  rfl

end General

section Examples

/-- The simple root and coroot of `SL₂` pair to `2`, and the fundamental weight `1` pairs to `1`
with the coroot. -/
theorem sl2_values : sl2.coroot 0 (sl2.root 0) = 2 ∧ sl2.coroot 0 1 = 1 ∧ sl2.root 0 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- In `PGL₂` the simple root generates the weight lattice and the coroot takes even values
only: no weight pairs to `1` with it. -/
theorem pgl2_values :
    pgl2.root 0 = 1 ∧ pgl2.coroot 0 (pgl2.root 0) = 2 ∧ ∀ x : ℤ, pgl2.coroot 0 x ≠ 1 := by
  refine ⟨rfl, by decide, fun x h => ?_⟩
  have h2 : pgl2.coroot 0 x = x * 2 := by
    change (zmultiplesHom ℤ (2 : ℤ)) x = x * 2
    rw [zmultiplesHom_apply, smul_eq_mul]
  omega

/-- In `GL₂` the determinant weight `(1, 1)` pairs to `0` with the coroot and is not a multiple
of the root, and the weight `(1, 0)` of the vector representation pairs to `1`. -/
theorem gl2_values :
    gl2.coroot 0 (1, 1) = 0 ∧ gl2.coroot 0 (1, 0) = 1 ∧ gl2.coroot 0 (gl2.root 0) = 2 ∧
      ∀ n : ℤ, n • gl2.root 0 ≠ ((1, 1) : ℤ × ℤ) := by
  refine ⟨by decide, by decide, by decide, fun n h => ?_⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change n • (1 : ℤ) = 1 at h1
  change n • (-1 : ℤ) = 1 at h2
  rw [smul_eq_mul] at h1 h2
  omega

/-- Type `B₂`, simply connected: `⟨α_1, α_0^∨⟩ = -2` and `⟨α_0, α_1^∨⟩ = -1`, the entries of
the Cartan matrix and not of its transpose. -/
theorem simplyConnected_typeB2_coroot_root :
    (simplyConnected typeB2 typeB2_isFiniteType_and_isIndecomposable.1 (by decide)).coroot 0
        ((simplyConnected typeB2 typeB2_isFiniteType_and_isIndecomposable.1
          (by decide)).root 1) = -2 ∧
      (simplyConnected typeB2 typeB2_isFiniteType_and_isIndecomposable.1 (by decide)).coroot 1
        ((simplyConnected typeB2 typeB2_isFiniteType_and_isIndecomposable.1
          (by decide)).root 0) = -1 :=
  ⟨by decide, by decide⟩

/-- The Cartan datum `B₂`, which is not simply laced, is the Cartan datum of a root datum. -/
theorem exists_cartan_eq_typeB2 : ∃ G : ReductiveDatum (Fin 2) (Fin 2 → ℤ), G.cartan = typeB2 :=
  ⟨simplyConnected typeB2 typeB2_isFiniteType_and_isIndecomposable.1 (by decide), rfl⟩

/-- Every root datum with Cartan datum `B₂` has `⟨α_1, α_0^∨⟩ = -2` and `⟨α_0, α_1^∨⟩ = -1`. -/
theorem coroot_root_of_cartan_eq_typeB2 {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum (Fin 2) Λ) (h : G.cartan = typeB2) :
    G.coroot 0 (G.root 1) = -2 ∧ G.coroot 1 (G.root 0) = -1 := by
  rw [G.coroot_root, G.coroot_root, h]
  exact ⟨by decide, by decide⟩

/-- Type `B₂`: the coweight of `K_1`, at the long root, is twice the simple coroot, and
`B(α_0, α_1) = B(α_1, α_0) = -2`. -/
theorem typeB2_rootPairing {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum (Fin 2) Λ) (h : G.cartan = typeB2) :
    G.latticeDatum.root 1 = (2 : ℤ) • G.coroot 1 ∧ G.latticeDatum.root 0 = G.coroot 0 ∧
      G.rootPairing 1 (G.root 0) = -2 ∧ G.rootPairing 0 (G.root 1) = -2 := by
  have hd1 : G.cartan.d 1 = 2 := by rw [h]; rfl
  have hd0 : G.cartan.d 0 = 1 := by rw [h]; rfl
  have h2 := G.coroot_root_of_cartan_eq_typeB2 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [G.latticeDatum_root, hd1]
    rfl
  · rw [G.latticeDatum_root, hd0, Nat.cast_one, one_smul]
  · rw [rootPairing, AddMonoidHom.smul_apply, hd1, h2.2]
    rfl
  · rw [rootPairing, AddMonoidHom.smul_apply, hd0, h2.1]
    rfl

/-- In the adjoint datum the simple roots are a basis of the weight lattice: every weight is a
combination of them. -/
theorem adjoint_sum_smul_root {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (hN : C.IsNormalized) (x : I → ℤ) :
    ∑ j, x j • (adjoint C hC hN).root j = x := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i
    (fun j _ hj => by
      change x j • (Pi.single j 1 : I → ℤ) i = 0
      rw [Pi.single_eq_of_ne (Ne.symm hj), smul_zero])
    (fun h => absurd (Finset.mem_univ i) h)]
  change x i • (Pi.single i 1 : I → ℤ) i = x i
  rw [Pi.single_eq_same, smul_eq_mul, mul_one]

/-- In the simply connected datum the simple coroots are the coordinates: a weight is determined
by its pairings with them, and every family of integers is the family of pairings of a weight. -/
theorem simplyConnected_coroot_apply {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (hN : C.IsNormalized) (i : I) (x : I → ℤ) :
    (simplyConnected C hC hN).coroot i x = x i :=
  rfl

end Examples

section RankOne

/-- In rank one on the lattice `ℤ` the simple root `α` and the value `c` of the simple coroot at
`1` satisfy `c * α = 2`: the datum is that of `SL₂` (`α = ± 2`) or of `PGL₂` (`α = ± 1`). -/
theorem coroot_one_mul_root (G : ReductiveDatum (Fin 1) ℤ) :
    G.coroot 0 1 * G.root 0 = 2 := by
  have h := G.coroot_root_self 0
  have h2 : G.coroot 0 (G.root 0) = G.root 0 * G.coroot 0 1 := by
    conv_lhs => rw [← mul_one (G.root 0), ← smul_eq_mul, map_zsmul, smul_eq_mul]
  rw [h2] at h
  rw [mul_comm]
  exact h

/-- In rank one on the lattice `ℤ` the simple root is `2`, `-2`, `1` or `-1`. -/
theorem root_mem_of_fin_one_int (G : ReductiveDatum (Fin 1) ℤ) :
    G.root 0 = 2 ∨ G.root 0 = -2 ∨ G.root 0 = 1 ∨ G.root 0 = -1 := by
  have h := G.coroot_one_mul_root
  have hdvd : G.root 0 ∣ 2 := Dvd.intro_left _ h
  have hle : |G.root 0| ≤ 2 := by
    have := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).mpr hdvd)
    simpa using this
  have hne : G.root 0 ≠ 0 := G.root_ne_zero 0
  rw [abs_le] at hle
  omega

/-- In rank one the symmetrizer is `1`: the simple root has square length `2`. -/
theorem d_eq_one_of_fin_one {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (G : ReductiveDatum (Fin 1) Λ) : G.cartan.d 0 = 1 := by
  obtain ⟨j, -, hj⟩ := G.isNormalized Finset.univ Finset.univ_nonempty
    (fun _ _ j hj => absurd (Finset.mem_univ j) hj)
  rwa [Subsingleton.elim j 0] at hj

end RankOne

section Uniqueness

variable {I : Type*} [Fintype I] {Λ Λ' : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']

/-- For two root data with the same Cartan matrix, no symmetrizer of the first is smaller than
that of the second: the indices at which it is smaller would form a union of connected
components of the Dynkin diagram, on which the second datum has a symmetrizer `1`. -/
theorem d_le_of_cartan_eq (G : ReductiveDatum I Λ) (G' : ReductiveDatum I Λ')
    (h : G.cartan.cartan = G'.cartan.cartan) (i : I) : G'.cartan.d i ≤ G.cartan.d i := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hcu : G'.cartan.IsComponentUnion
      (Finset.univ.filter fun j => G.cartan.d j < G'.cartan.d j) := by
    intro a ha b hb hlink
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' : G'.cartan.d b ≤ G.cartan.d b :=
      not_lt.mp fun hc => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hc⟩)
    have h1 := G.cartan.symm a b
    have h2 := G'.cartan.symm a b
    rw [h] at h1
    have hx : G'.cartan.cartan a b ≠ 0 := ne_of_lt hlink
    have key : ((G.cartan.d a : ℤ) * G'.cartan.d b) * G'.cartan.cartan a b =
        ((G'.cartan.d a : ℤ) * G.cartan.d b) * G'.cartan.cartan a b := by
      linear_combination (G'.cartan.d b : ℤ) * h1 - (G.cartan.d b : ℤ) * h2
    have key2 : G.cartan.d a * G'.cartan.d b = G'.cartan.d a * G.cartan.d b := by
      exact_mod_cast mul_right_cancel₀ hx key
    have key3 : G.cartan.d a * G'.cartan.d b < G'.cartan.d a * G.cartan.d b :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hb')
        (Nat.mul_lt_mul_of_pos_right ha' (G.cartan.d_pos b))
    omega
  obtain ⟨j, hj, hj1⟩ :=
    G'.isNormalized _ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩ hcu
  have hj' := (Finset.mem_filter.mp hj).2
  have hpos := G.cartan.d_pos j
  omega

/-- The symmetrizers of a root datum are determined by its Cartan matrix. -/
theorem d_eq_of_cartan_eq (G : ReductiveDatum I Λ) (G' : ReductiveDatum I Λ')
    (h : G.cartan.cartan = G'.cartan.cartan) : G.cartan.d = G'.cartan.d :=
  funext fun i => le_antisymm (d_le_of_cartan_eq G' G h.symm i) (d_le_of_cartan_eq G G' h i)

/-- The Cartan datum of a root datum is determined by its Cartan matrix, the pairings of the
simple roots with the simple coroots: the normalisation leaves no choice of the symmetrizers. -/
theorem cartan_eq_of_cartan_eq (G : ReductiveDatum I Λ) (G' : ReductiveDatum I Λ')
    (h : G.cartan.cartan = G'.cartan.cartan) : G.cartan = G'.cartan := by
  have hd := d_eq_of_cartan_eq G G' h
  generalize G.cartan = C at h hd
  generalize G'.cartan = C' at h hd
  cases C
  cases C'
  obtain rfl := h
  obtain rfl := hd
  rfl

/-- Two root data whose simple roots and coroots pair in the same way have the same Cartan
datum. -/
theorem cartan_eq_of_coroot_root_eq (G : ReductiveDatum I Λ) (G' : ReductiveDatum I Λ')
    (h : ∀ i j, G.coroot i (G.root j) = G'.coroot i (G'.root j)) : G.cartan = G'.cartan :=
  cartan_eq_of_cartan_eq G G' (Matrix.ext fun i j => by
    rw [← G.coroot_root, ← G'.coroot_root, h])

/-- The entry `α_i · α_j` of the symmetrised Cartan matrix is determined by the pairings of the
simple roots with the simple coroots. -/
theorem rootPairing_root_eq_of_coroot_root_eq (G : ReductiveDatum I Λ) (G' : ReductiveDatum I Λ')
    (h : ∀ i j, G.coroot i (G.root j) = G'.coroot i (G'.root j)) (i j : I) :
    G.rootPairing i (G.root j) = G'.rootPairing i (G'.root j) := by
  rw [G.rootPairing_root, G'.rootPairing_root, cartan_eq_of_coroot_root_eq G G' h]

end Uniqueness

section RankTwo

/-- `SL₃`: in the coordinates on the fundamental weights the simple roots are `(2, -1)` and
`(-1, 2)`, they pair to `-1` with the coroot of the other, and both symmetrizers are `1`. -/
theorem sl3_values :
    sl3.root 0 = ![2, -1] ∧ sl3.root 1 = ![-1, 2] ∧ sl3.coroot 0 (sl3.root 1) = -1 ∧
      sl3.coroot 1 (sl3.root 0) = -1 ∧ sl3.cartan.d = ![1, 1] :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The centre of `SL₃` has order three: the highest weight `(1, 0)` of the vector
representation is no combination of the simple roots, and its triple is `2 α_0 + α_1`. -/
theorem sl3_fundamental_weight :
    (∀ a b : ℤ, a • sl3.root 0 + b • sl3.root 1 ≠ ![1, 0]) ∧
      (2 : ℤ) • sl3.root 0 + (1 : ℤ) • sl3.root 1 = (3 : ℤ) • ![1, 0] := by
  rw [sl3_values.1, sl3_values.2.1]
  refine ⟨fun a b h => ?_, by decide⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  omega

/-- `GL₃`: the determinant weight `(1, 1, 1)` pairs to `0` with both simple coroots, the highest
weight `(1, 0, 0)` of the vector representation pairs to `1` and `0`, and the simple roots pair
by the Cartan matrix of `A₂`. -/
theorem gl3_values :
    gl3.coroot 0 ![1, 1, 1] = 0 ∧ gl3.coroot 1 ![1, 1, 1] = 0 ∧ gl3.coroot 0 ![1, 0, 0] = 1 ∧
      gl3.coroot 1 ![1, 0, 0] = 0 ∧ gl3.coroot 0 (gl3.root 1) = -1 ∧
      gl3.coroot 1 (gl3.root 0) = -1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Restricting the weights of `GL₃` to `SL₃`, by `x ↦ (⟨x, α_0^∨⟩, ⟨x, α_1^∨⟩)`, maps the
simple roots of `GL₃` to those of `SL₃`. -/
theorem gl3_coroot_root_eq_sl3_root (j : Fin 2) :
    (fun i => gl3.coroot i (gl3.root j)) = sl3.root j :=
  funext fun i => gl3.coroot_root i j

/-- The determinant weight of `GL₃` is no combination of the simple roots: `GL₃` is not
semisimple. -/
theorem gl3_det_ne (a b : ℤ) : a • gl3.root 0 + b • gl3.root 1 ≠ ![1, 1, 1] := by
  intro h
  have h0 := congrArg (gl3.coroot 0) h
  have h1 := congrArg (gl3.coroot 1) h
  rw [map_add, map_zsmul, map_zsmul, gl3_values.1, gl3.coroot_root, gl3.coroot_root] at h0
  rw [map_add, map_zsmul, map_zsmul, gl3_values.2.1, gl3.coroot_root, gl3.coroot_root] at h1
  have e00 : gl3.cartan.cartan 0 0 = 2 := by decide
  have e01 : gl3.cartan.cartan 0 1 = -1 := by decide
  have e10 : gl3.cartan.cartan 1 0 = -1 := by decide
  have e11 : gl3.cartan.cartan 1 1 = 2 := by decide
  rw [e00, e01, smul_eq_mul, smul_eq_mul] at h0
  rw [e10, e11, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrFun h 0
  have h3 := congrFun h 1
  have r0 : gl3.root 0 = ![1, -1, 0] := rfl
  have r1 : gl3.root 1 = ![0, 1, -1] := rfl
  rw [r0, r1] at h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2 h3
  omega

end RankTwo

section Duality

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (C : CartanDatum I) (hC : C.IsFiniteType)
  (hN : C.IsNormalized) (h : ∀ i j, C.cartan i j = G.cartan.cartan j i)

/-- The Langlands dual exchanges the simple roots and coroots: the coroot `i` of the dual pairs
with the root `j` of the dual as the coroot `j` of `G` pairs with the root `i` of `G`. -/
theorem langlandsDual_coroot_root (i j : I) :
    (G.langlandsDual C hC hN h).coroot i ((G.langlandsDual C hC hN h).root j) =
      G.coroot j (G.root i) :=
  rfl

/-- The Cartan matrix of the Langlands dual is the transpose of that of `G`. -/
theorem langlandsDual_cartan (i j : I) :
    (G.langlandsDual C hC hN h).cartan.cartan i j = G.cartan.cartan j i :=
  h i j

include hC hN h in
/-- The Cartan datum of the Langlands dual is determined by `G`: two normalised Cartan data of
finite type with the transposed Cartan matrix are equal. -/
theorem langlandsDual_cartan_unique (C' : CartanDatum I) (hC' : C'.IsFiniteType)
    (hN' : C'.IsNormalized) (h' : ∀ i j, C'.cartan i j = G.cartan.cartan j i) : C = C' :=
  cartan_eq_of_cartan_eq (G.langlandsDual C hC hN h) (G.langlandsDual C' hC' hN' h')
    (Matrix.ext fun i j => (h i j).trans (h' i j).symm)

include h in
/-- Along an edge of the Dynkin diagram the symmetrizers of the Langlands dual are inversely
proportional to those of `G`: short roots of `G` have long coroots. -/
theorem langlandsDual_d_mul_d {i j : I} (hij : G.cartan.IsLinked i j) :
    C.d i * G.cartan.d i = C.d j * G.cartan.d j := by
  have h1 := G.cartan.symm i j
  have h2 := C.symm i j
  rw [h i j, h j i] at h2
  have hx : G.cartan.cartan i j ≠ 0 := ne_of_lt hij
  have key : ((C.d i : ℤ) * G.cartan.d i) * G.cartan.cartan i j =
      ((C.d j : ℤ) * G.cartan.d j) * G.cartan.cartan i j := by
    linear_combination (C.d i : ℤ) * h1 + (G.cartan.d j : ℤ) * h2
  exact_mod_cast mul_right_cancel₀ hx key

/-- The Langlands dual of the Langlands dual is `G`, under the identification of a weight `x`
with the evaluation at `x`: the simple roots are the evaluations at the simple roots of `G`, the
simple coroots evaluate at the simple coroots of `G`, and the Cartan datum is that of `G`. -/
theorem langlandsDual_langlandsDual (i : I) (x : Λ) :
    ((G.langlandsDual C hC hN h).langlandsDual G.cartan G.isFiniteType G.isNormalized
        fun i j => (h j i).symm).root i = AddMonoidHom.eval (G.root i) ∧
      ((G.langlandsDual C hC hN h).langlandsDual G.cartan G.isFiniteType G.isNormalized
        fun i j => (h j i).symm).coroot i (AddMonoidHom.eval x) = G.coroot i x ∧
      ((G.langlandsDual C hC hN h).langlandsDual G.cartan G.isFiniteType G.isNormalized
        fun i j => (h j i).symm).cartan = G.cartan :=
  ⟨rfl, rfl, rfl⟩

/-- A root datum with symmetric Cartan matrix has a Langlands dual with the same Cartan
datum. -/
theorem langlandsDual_of_symm (hs : ∀ i j, G.cartan.cartan i j = G.cartan.cartan j i) :
    (G.langlandsDual G.cartan G.isFiniteType G.isNormalized hs).cartan = G.cartan :=
  rfl

/-- In rank one the Cartan matrix is its own transpose. -/
theorem cartan_comm_of_fin_one {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum (Fin 1) Λ) (i j : Fin 1) :
    G.cartan.cartan i j = G.cartan.cartan j i := by
  rw [Subsingleton.elim i j]

/-- The Langlands dual of `SL₂` is `PGL₂`: under the identification of a coweight `μ` with the
integer `μ 1`, the simple root of the dual is `1` and its simple coroot is the multiplication
by `2`. -/
theorem langlandsDual_sl2 (μ : ℤ →+ ℤ) :
    (sl2.langlandsDual sl2.cartan sl2.isFiniteType sl2.isNormalized
        sl2.cartan_comm_of_fin_one).root 0 1 = pgl2.root 0 ∧
      (sl2.langlandsDual sl2.cartan sl2.isFiniteType sl2.isNormalized
        sl2.cartan_comm_of_fin_one).coroot 0 μ = pgl2.coroot 0 (μ 1) := by
  refine ⟨rfl, ?_⟩
  change μ 2 = (zmultiplesHom ℤ (2 : ℤ)) (μ 1)
  rw [zmultiplesHom_apply]
  calc μ 2 = μ ((2 : ℤ) • (1 : ℤ)) := by norm_num
    _ = (2 : ℤ) • μ 1 := map_zsmul μ 2 1
    _ = μ 1 • 2 := by rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- The Langlands dual of `PGL₂` is `SL₂`: under the identification of a coweight `μ` with the
integer `μ 1`, the simple root of the dual is `2` and its simple coroot is the identity. -/
theorem langlandsDual_pgl2 (μ : ℤ →+ ℤ) :
    (pgl2.langlandsDual pgl2.cartan pgl2.isFiniteType pgl2.isNormalized
        pgl2.cartan_comm_of_fin_one).root 0 1 = sl2.root 0 ∧
      (pgl2.langlandsDual pgl2.cartan pgl2.isFiniteType pgl2.isNormalized
        pgl2.cartan_comm_of_fin_one).coroot 0 μ = sl2.coroot 0 (μ 1) :=
  ⟨by decide, rfl⟩

/-- The Langlands dual of the simply connected datum of `C` is the adjoint datum of the
transposed Cartan datum `C'`, under the identification of `x` in the root lattice of `C'` with
the coweight `y ↦ ∑ j, x j * y j`: the simple roots are the coordinates and the simple coroots
agree. -/
theorem langlandsDual_simplyConnected [DecidableEq I] (C C' : CartanDatum I)
    (hC : C.IsFiniteType) (hN : C.IsNormalized) (hC' : C'.IsFiniteType) (hN' : C'.IsNormalized)
    (h : ∀ i j, C'.cartan i j = C.cartan j i) (i : I) (x : I → ℤ) :
    ((simplyConnected C hC hN).langlandsDual C' hC' hN' h).root i =
        Pi.evalAddMonoidHom (fun _ => ℤ) i ∧
      ((simplyConnected C hC hN).langlandsDual C' hC' hN' h).coroot i
          (∑ j, x j • Pi.evalAddMonoidHom (fun _ => ℤ) j) = (adjoint C' hC' hN').coroot i x := by
  refine ⟨rfl, ?_⟩
  change (∑ j, x j • Pi.evalAddMonoidHom (fun _ => ℤ) j) (fun l => C.cartan l i) =
    ∑ j, C'.cartan i j * x j
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AddMonoidHom.smul_apply, Pi.evalAddMonoidHom_apply, smul_eq_mul, h, mul_comm]

/-- Type `C₂` is the transpose of type `B₂`, of finite type and normalised, with the long and
the short simple root exchanged: the Langlands dual of a root datum of type `B₂` exists and is
of type `C₂`. -/
theorem typeC2_values :
    typeC2.IsFiniteType ∧ typeC2.IsNormalized ∧ (∀ i j, typeC2.cartan i j = typeB2.cartan j i) ∧
      typeC2.d = ![2, 1] ∧ typeB2.d = ![1, 2] :=
  ⟨isFiniteType_of_fin_two _ (by decide), by decide,
    fun i j => by fin_cases i <;> fin_cases j <;> decide, rfl, rfl⟩

/-- The Langlands dual of a root datum of type `B₂` has the symmetrizers `(2, 1)`: the
coroot of the short simple root is long. -/
theorem langlandsDual_typeB2_d {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (G : ReductiveDatum (Fin 2) Λ) (hG : G.cartan = typeB2)
    (C : CartanDatum (Fin 2)) (hC : C.IsFiniteType) (hN : C.IsNormalized)
    (h : ∀ i j, C.cartan i j = G.cartan.cartan j i) :
    (G.langlandsDual C hC hN h).cartan.d = ![2, 1] := by
  have e : C = typeC2 :=
    langlandsDual_cartan_unique G C hC hN h typeC2 typeC2_values.1 typeC2_values.2.1
      (fun i j => by rw [hG]; exact typeC2_values.2.2.1 i j)
  change C.d = ![2, 1]
  rw [e]
  rfl

end Duality

section Mathlib

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The simple roots and coroots of a reductive datum are a base of a finite reduced root datum of
Mathlib. -/
theorem exists_rootDatum_base (G : ReductiveDatum I Λ) :
    ∃ (P : RootDatum G.cartan.roots Λ (Module.Dual ℤ Λ)) (b : P.Base) (e : I ≃ b.support),
      Finite G.cartan.roots ∧ P.IsReduced ∧
        ∀ i, P.root (e i) = G.root i ∧ ∀ x, P.toLinearMap x (P.coroot (e i)) = G.coroot i x := by
  classical
  refine ⟨FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum G,
    FurtherNotions.QuantumGroup.ReductiveDatum.base G,
    FurtherNotions.QuantumGroup.CartanDatum.IsFiniteType.supportEquiv _ G.coroot_root G.isFiniteType,
    G.isFiniteType.finite_roots, inferInstance, fun i => ⟨?_, fun x => ?_⟩⟩
  · exact FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum_root_simpleIndex G i
  · exact DFunLike.congr_fun
      (FurtherNotions.QuantumGroup.ReductiveDatum.rootDatum_coroot_simpleIndex G i) x

/-- The simple roots and coroots of a base of a finite reduced root datum of Mathlib are those of
exactly one reductive datum. -/
theorem existsUnique_of_base {ι Λ' : Type*} [Finite ι] [AddCommGroup Λ'] {P : RootDatum ι Λ Λ'}
    [P.IsReduced] (b : P.Base) :
    ∃! G : ReductiveDatum b.support Λ,
      ∀ i, G.root i = P.root i ∧ ∀ x, G.coroot i x = P.toLinearMap x (P.coroot i) := by
  classical
  obtain ⟨G, -, h, -⟩ := FurtherNotions.QuantumGroup.ReductiveDatum.exists_equiv_rootDatum b
  refine ⟨G, h, fun G' h' => FurtherNotions.QuantumGroup.ReductiveDatum.eq_of_root_coroot
    (funext fun i => (h' i).1.trans (h i).1.symm) (funext fun i => AddMonoidHom.ext fun x => ?_)⟩
  exact ((h' i).2 x).trans ((h i).2 x).symm

end Mathlib

section NonExamples

/-- The simple root `1` with the simple coroot `1` is not a root datum: they pair to `1`. -/
theorem not_exists_root_one_coroot_id :
    ¬ ∃ G : ReductiveDatum (Fin 1) ℤ, G.root 0 = 1 ∧ G.coroot 0 = AddMonoidHom.id ℤ := by
  rintro ⟨G, h1, h2⟩
  have h := G.coroot_root_self 0
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- A lattice of rank one carries no root datum with two simple roots. -/
theorem isEmpty_fin_two_int : IsEmpty (ReductiveDatum (Fin 2) ℤ) :=
  ⟨fun G => by
    have h := G.card_le_finrank
    rw [Fintype.card_fin, Module.finrank_self] at h
    omega⟩

/-- The affine Cartan datum `A₁⁽¹⁾` is the Cartan datum of no root datum. -/
theorem cartan_ne_affineA1 {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (G : ReductiveDatum (Fin 2) Λ) : G.cartan ≠ affineA1 := fun h =>
  absurd (h ▸ G.isFiniteType ![1, 1] (by decide)) (by decide)

/-- The two roots `2` and `-2` of the lattice `ℤ` with the coroots `1` and `-1`, which pair by
the affine Cartan matrix `A₁⁽¹⁾`, are not the simple roots of a root datum. -/
theorem not_exists_root_two_neg_two :
    ¬ ∃ G : ReductiveDatum (Fin 2) ℤ, G.root 0 = 2 ∧ G.root 1 = -2 :=
  fun ⟨G, _, _⟩ => isEmpty_fin_two_int.false G

/-- The Cartan datum of `A₁` with the symmetrizer `2` is the Cartan datum of no root datum: the
simple root of `SL₂` has square length `2`, not `4`. -/
theorem not_exists_d_eq_two :
    ¬ ∃ G : ReductiveDatum (Fin 1) ℤ, G.cartan.d 0 = 2 := by
  rintro ⟨G, h⟩
  rw [G.d_eq_one_of_fin_one] at h
  exact absurd h (by decide)

end NonExamples

end ReductiveDatum

end QuantumGroup
