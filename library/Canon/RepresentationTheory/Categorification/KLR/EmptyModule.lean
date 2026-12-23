import Canon.RepresentationTheory.Categorification.KLR.Prelude

noncomputable section

open CategoryTheory TensorProduct QuiverHecke

universe v

namespace SimpleGraph

universe u

variable {I : Type*} (G : SimpleGraph I)

section EmptyModule

variable (k : Type u) [CommRing k]

/-- The idempotent `1_∅` in the hull on no strands, whose own `1` is not identified with `1_∅`
(wider than the print's `R(∅) = k`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrEmptyIdem : G.KlrHull k (0 : I →₀ ℕ).degree := Hull.gen _ _ ∅ (.idem fun a => a.elim0)

/-- Every generator of `R(∅)` is `1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem gen_eq_klrEmptyIdem (g : Gen I (0 : I →₀ ℕ).degree) :
    (Hull.gen _ _ ∅ g : G.KlrHull k (0 : I →₀ ℕ).degree) = G.klrEmptyIdem k := by
  cases g with
  | idem i => exact congrArg _ (congrArg _ (funext fun a => a.elim0))
  | dot a _ => exact a.elim0
  | cross c _ => exact c.elim0

/-- The augmentation `R(∅) → k`, `1_∅ ↦ 1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrEmptyAug : G.KlrHull k (0 : I →₀ ℕ).degree →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun _ => 1, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem ν ν' =>
        rw [if_pos (funext fun a => a.elim0)]
        simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_one]
      | dot a => exact a.elim0
      | cross c => exact c.elim0
      | dot_comm a => exact a.elim0
      | quad c => exact c.elim0
      | far c => exact c.elim0
      | braid c => exact c.elim0
      | mixed c => exact c.elim0
    · exact absurd h (Set.notMem_empty _)⟩

/-- The augmentation sends every generator of `R(∅)` to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyAug_gen (g : Gen I (0 : I →₀ ℕ).degree) :
    G.klrEmptyAug k (Hull.gen _ _ ∅ g) = 1 := by
  rw [Hull.gen, klrEmptyAug, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The empty sequence is the one sequence of weight `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`∅` is the empty sequence).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem empty_mem_seq_zero :
    (fun a : Fin (0 : I →₀ ℕ).degree => (a.elim0 : I)) ∈ KLR.seq _ (0 : I →₀ ℕ) := by
  have : IsEmpty (Fin (0 : I →₀ ℕ).degree) := ⟨fun a => a.elim0⟩
  show Finset.univ.val.map _ = _
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, map_zero]

/-- `1_0 = 1_∅`: the unit of weight `0` is the idempotent of the empty sequence.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrUnit_zero_eq_klrEmptyIdem : G.klrUnit k 0 = G.klrEmptyIdem k := by
  rw [klrUnit_eq_sum, Finset.sum_eq_single_of_mem _
    ((KLR.seq_finite _ _).mem_toFinset.2 empty_mem_seq_zero)
    (fun b _ hb => absurd (funext fun a => a.elim0) hb)]
  rfl

/-- The augmentation sends `1_0` to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyAug_klrUnit : G.klrEmptyAug k (G.klrUnit k 0) = 1 := by
  rw [klrUnit_zero_eq_klrEmptyIdem, klrEmptyIdem, klrEmptyAug_gen]

/-- `R(∅)` acts on `k` through the augmentation.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`P_∅ = k` as a module over `R(∅) = k`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[instance_reducible]
def klrEmptyModuleK : Module (G.KlrHull k (0 : I →₀ ℕ).degree) k :=
  Module.compHom k (G.klrEmptyAug k).toRingHom

attribute [local instance] klrEmptyModuleK

/-- **The one-dimensional module over `R(∅)`**: `k`, in degree `0`, `R(∅)` acting through the
augmentation; the module `P_∅` whose induction gives the unit of `K₀(R)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
where this module is introduced, and the proof of Proposition 3.3, where it is used.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrEmptyModule : G.GradedKlrModule.{u} k 0 where
  carrier := k
  instTower := ⟨fun c a x => show G.klrEmptyAug k (c • a) * x = c * (G.klrEmptyAug k a * x) by
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  grading d := if d = 0 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun d => by
      by_cases hd : d = 0
      · subst hd
        rw [iSup₂_eq_bot.2 fun j hj => if_neg hj]
        exact disjoint_bot_right
      · show Disjoint (if d = 0 then ⊤ else ⊥) _
        rw [if_neg hd]
        exact disjoint_bot_left)
    (eq_top_iff.2 (le_iSup_of_le 0 (by rw [if_pos rfl])))
  gen_smul_mem g d x hx := by
    cases g with
    | idem i =>
      show G.klrEmptyAug k _ * x ∈ _
      rw [klrEmptyAug_gen, one_mul, show G.klrDegree (Gen.idem i) = 0 from rfl, add_zero]
      exact hx
    | dot a _ => exact a.elim0
    | cross c _ => exact c.elim0
  klrUnit_smul x := show G.klrEmptyAug k (G.klrUnit k 0) * x = x by
    rw [klrEmptyAug_klrUnit, one_mul]

variable {G k}

/-- On a graded `R(∅)`-module every `a` acts as the scalar given by the augmentation.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem GradedKlrModule.smul_eq_klrEmptyAug_smul (M : G.GradedKlrModule.{v} k 0)
    (a : G.KlrHull k (0 : I →₀ ℕ).degree) (m : M.carrier) : a • m = G.klrEmptyAug k a • m := by
  have he : ∀ m : M.carrier, G.klrEmptyIdem k • m = m := fun m => by
    have h := M.klrUnit_smul m
    rwa [klrUnit_zero_eq_klrEmptyIdem] at h
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k _ a
  induction a using FreeAlgebra.induction generalizing m with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
  | grade1 g =>
    show (Hull.gen _ _ ∅ g : G.KlrHull k (0 : I →₀ ℕ).degree) • m =
      G.klrEmptyAug k (Hull.gen _ _ ∅ g) • m
    rw [klrEmptyAug_gen, one_smul, gen_eq_klrEmptyIdem, he]
  | mul x y hx hy => rw [map_mul, mul_smul, hy, smul_comm, hx, map_mul, mul_comm, mul_smul]
  | add x y hx hy => rw [map_add, add_smul, hx, hy, map_add, add_smul]

end EmptyModule

end SimpleGraph
