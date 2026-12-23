import Canon.Lemmas.Links3.PDG.DualPair
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Published3.PDG.DualPair

/-!
# Tests for dual p-complexes

* A duality identifies `Q` with the linear forms on `P`, with their degrees and with the
  differential `f ↦ -f ∘ ∂`, and `P` is finite-dimensional.
* Every finite-dimensional p-complex has a dual, and duality is symmetric.
* A duality has dual bases, and dual bases give a duality.
* The ground field is its own dual.  It is not dual to a shift of itself, nor to zero.
-/

namespace Published3.PDG.DualPairSanity

open Module

universe u

section General

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} {P Q : PDG.Mod (ground k p δ)}

/-- Property. The pairing identifies `Q` with the dual space of `P`. -/
theorem bijective_pairing (D : DualPair P Q) :
    Function.Bijective fun (y : Q.carrier) => (D.pairing.flip y : Dual k P.carrier) :=
  have := D.isPerfPair
  LinearMap.IsPerfPair.bijective_right D.pairing

/-- Property. The differential of `Q` is `f ↦ -f ∘ ∂` on the linear forms on `P`. -/
theorem pairing_d (D : DualPair P Q) (y : Q.carrier) :
    (D.pairing.flip (Q.d y) : Dual k P.carrier) = -(D.pairing.flip y) ∘ₗ P.d :=
  LinearMap.ext fun x => (neg_eq_iff_eq_neg.2 (D.pairing_d x y)).symm

/-- Property. The piece of degree `n` of `Q` consists of the forms that vanish on all pieces of `P`
but that of degree `-n`. -/
theorem mem_grading_iff (D : DualPair P Q) (n : ℤ) (y : Q.carrier) :
    y ∈ Q.grading n ↔ ∀ i, i + n ≠ 0 → ∀ x ∈ P.grading i, D.pairing x y = 0 :=
  ⟨fun hy i hi x hx => D.pairing_degree i n hi x hx y hy, D.mem_grading⟩

/-- Property. Only finite-dimensional complexes have a duality. -/
theorem finiteDimensional (D : DualPair P Q) : FiniteDimensional k P.carrier :=
  have := D.isPerfPair
  have : IsReflexive k P.carrier := .of_isPerfPair D.pairing
  inferInstance

/-- Property. Duality is symmetric. -/
theorem nonempty_symm (D : DualPair P Q) : Nonempty (DualPair Q P) :=
  have := D.isPerfPair
  ⟨{ pairing := D.pairing.flip
     isPerfPair := inferInstance
     pairing_degree := fun i j hij y hy x hx => D.pairing_degree j i (by rwa [add_comm]) x hx y hy
     pairing_d := fun y x => (neg_eq_iff_eq_neg.2 (D.pairing_d x y)).symm }⟩

/-- Property. A pairing is a duality if and only if it has dual bases of homogeneous vectors. -/
theorem exists_dualBases_iff (b : P.carrier →ₗ[k] Q.carrier →ₗ[k] k) :
    (∃ D : DualPair P Q, D.pairing = b) ↔ ∃ D : PDG.Mod.DualPair P Q, D.pairing = b := by
  constructor
  · rintro ⟨D, rfl⟩
    exact D.exists_dualBases
  · rintro ⟨D, rfl⟩
    refine ⟨{ pairing := D.pairing
              isPerfPair := ?_
              pairing_degree := D.pairing_degree
              pairing_d := fun x y => eq_neg_of_add_eq_zero_left (D.pairing_d x y) }, rfl⟩
    have : Module.Finite k P.carrier :=
      Module.Finite.of_surjective (Fintype.linearCombination k D.left) fun x =>
        ⟨fun i => D.pairing x (D.right i), D.sum_left x⟩
    refine .of_injective ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
      ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    · rw [← D.sum_left x]
      simp [hx]
    · have h (x) : D.pairing x y = 0 := LinearMap.congr_fun hy x
      rw [← D.sum_right y]
      simp [h]

/-- Property. Every finite-dimensional p-complex has a dual. -/
theorem exists_dualPair [CharP k p] (P : PDG.Mod (ground k p δ)) [FiniteDimensional k P.carrier] :
    ∃ Q : PDG.Mod (ground k p δ), Nonempty (DualPair P Q) := by
  obtain ⟨Q, ⟨D⟩⟩ := PDG.Mod.exists_dualPair (PDG.Ground.bijective_algebraMap k p δ) P
  obtain ⟨D', -⟩ := (exists_dualBases_iff D.pairing).2 ⟨D, rfl⟩
  exact ⟨Q, ⟨D'⟩⟩

end General

section Field

/-- Value. The ground field is its own dual. -/
theorem nonempty_regular {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} :
    Nonempty (DualPair (PDG.Mod.regular (ground k p δ)) (PDG.Mod.regular (ground k p δ))) :=
  ⟨{ pairing := show k →ₗ[k] k →ₗ[k] k from LinearMap.mul k k
     isPerfPair := show (LinearMap.mul k k).IsPerfPair from
       .of_injective (fun x y h => by simpa using LinearMap.congr_fun h 1)
         fun x y h => by simpa using LinearMap.congr_fun h 1
     pairing_degree := fun i j hij (x : k) hx (y : k) hy => by
       change x ∈ (if i = 0 then (⊤ : Submodule k k) else ⊥) at hx
       change y ∈ (if j = 0 then (⊤ : Submodule k k) else ⊥) at hy
       show x * y = 0
       split_ifs at hx hy with hi hj hj
       · omega
       · simp_all
       · simp_all
       · simp_all
     pairing_d := fun (x y : k) => by
       show (0 : k) * y = -(x * 0)
       simp }⟩

/-- Non-example. The ground field in degree zero is not dual to the one in degree one. -/
theorem isEmpty_shift (k : Type) [Field k] : IsEmpty (DualPair (PDG.Mod.regular (ground k 2 1))
    ((PDG.Mod.regular (ground k 2 1)).shift 1)) := by
  refine ⟨fun D => ?_⟩
  have hk (x : k) : x ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) := by simp
  have h : (D.pairing.flip (1 : k) : Dual k k) = 0 := LinearMap.ext fun x =>
    D.pairing_degree 0 1 one_ne_zero x (hk x) _ (hk 1)
  exact one_ne_zero (α := k) ((bijective_pairing D).1 (h.trans (map_zero D.pairing.flip).symm))

/-- Non-example. The zero complex is dual to no other complex. -/
theorem subsingleton_of_dualPair (k : Type) [Field k] (P Q : PDG.Mod (ground k 2 1))
    (D : DualPair P Q) (hP : Subsingleton P.carrier) : Subsingleton Q.carrier := by
  refine ⟨fun y z => (bijective_pairing D).1 ?_⟩
  exact LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end Field

end Published3.PDG.DualPairSanity
