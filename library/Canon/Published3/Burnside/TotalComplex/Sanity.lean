/-
Tests for the total complex of a Burnside functor.
-/
import Canon.Published3.Burnside.TotalComplex

/-!
# Tests for the total complex of a Burnside functor

* The complex starts in degree `k` and ends in degree `k + n`.
* Its boundary is the boundary of chains.
* For the functor on the cube of dimension one given by a correspondence, a chain of degree one is a
  cycle exactly if the linearisation of the correspondence kills it.
-/

namespace Published3.BurnsideFunctor.Sanity

universe u

open CategoryTheory Burnside

variable {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u})
  {s : (Fin n → Bool) → (Fin n → Bool) → ZMod 2} (hs : IsCubeSignAssignment s) (k : ℕ)

/-- The complex has no chains below the degree `k`. -/
theorem subsingleton_X_of_lt {m : ℕ} (hm : m < k) :
    Subsingleton ((totalComplex F hs k).X m) :=
  ⟨fun _ _ => funext fun v => absurd v.2 (by omega)⟩

/-- The complex has no chains above the degree `k + n`. -/
theorem subsingleton_X_of_gt {m : ℕ} (hm : k + n < m) :
    Subsingleton ((totalComplex F hs k).X m) :=
  ⟨fun _ _ => funext fun v => absurd v.2 (by
    have := v.1.weight_le
    omega)⟩

/-- The boundary of the complex is the boundary of chains. -/
theorem totalComplex_d (m : ℕ) :
    (totalComplex F hs k).d (m + 1) m = ModuleCat.ofHom (boundary F s k m) :=
  ChainComplex.of_d (fun m => ModuleCat.of ℤ (Chain F k m))
    (fun m => ModuleCat.ofHom (boundary F s k m)) m

/-- On the cube of dimension one any signs are a sign assignment. -/
theorem isCubeSignAssignment_one (s : (Fin 1 → Bool) → (Fin 1 → Bool) → ZMod 2) :
    IsCubeSignAssignment s := by
  intro u w _ hw
  have := (Cube.mk u).weight_le
  omega

/-- For the functor given by a correspondence on the cube of dimension one, a chain of degree one is
a cycle exactly if the linearisation of the correspondence kills it. -/
theorem d_eq_zero_iff {X Y : FiniteSet.{u}} (A : X ⟶ Y)
    (s : (Fin 1 → Bool) → (Fin 1 → Bool) → ZMod 2) (c : Chain (cubeArrowFunctor A) 0 1) :
    ((totalComplex (cubeArrowFunctor A) (isCubeSignAssignment_one s) 0).d 1 0).hom c = 0 ↔
      linearization A (c ⟨⟨fun _ => true⟩, by decide⟩) = 0 := by
  rw [totalComplex_d]
  change boundary (cubeArrowFunctor A) s 0 0 c = 0 ↔ _
  have h1 : (-1 : ℤ) ^ (s (fun _ => true) fun _ => false).val ≠ 0 := pow_ne_zero _ (by decide)
  constructor
  · intro h
    have h2 := boundary_arrow A s 0 c
    rw [h] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left h1
  · intro h
    funext v
    have hv : v = ⟨⟨fun _ => false⟩, by decide⟩ := by
      obtain ⟨⟨v⟩, hv⟩ := v
      refine Subtype.ext (congrArg Cube.mk (funext fun i => ?_))
      by_contra hi
      have h3 : 0 < (Finset.univ.filter fun i => v i = true).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
          Bool.eq_true_of_not_eq_false hi⟩⟩
      change (Finset.univ.filter fun i => v i = true).card + 0 = 0 at hv
      omega
    rw [hv]
    refine (boundary_arrow A s 0 c).trans ?_
    rw [h, smul_zero]
    rfl

end Published3.BurnsideFunctor.Sanity
