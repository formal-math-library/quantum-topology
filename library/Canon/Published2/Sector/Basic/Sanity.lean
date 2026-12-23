/-
Tests for amplified endomorphisms and their intertwiners.
-/
import Canon.Published2.Sector.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block

/-!
# Tests for amplified endomorphisms

The endomorphisms of an algebra are amplified endomorphisms with one index, and their intertwiners
are the elements of the algebra that the theory of sectors uses. Amplified endomorphisms have
direct sums, and an idempotent intertwiner cuts one out.
-/

namespace Published2.AmplifiedEndSanity

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The matrix with one entry. -/
def entry (x : A) : Matrix Unit Unit A :=
  Matrix.of fun _ _ => x

theorem entry_mul (x y : A) : entry x * entry y = entry (x * y) := by
  ext
  simp only [entry, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]

omit [Ring A] in
theorem entry_injective {x y : A} (h : entry x = entry y) : x = y :=
  congrFun (congrFun h ()) ()

/-- Example. An endomorphism of `A` is an amplified endomorphism with one index. -/
def ofEndo (φ : A →ₐ[k] A) : AmplifiedEnd k A where
  index := Unit
  toHom :=
    { toFun := fun a => entry (φ a)
      map_smul' := fun c a => by ext; exact map_smul φ c a
      map_zero' := by ext; exact map_zero φ
      map_add' := fun a b => by ext; exact map_add φ a b
      map_mul' := fun a b => (congrArg entry (map_mul φ a b)).trans (entry_mul _ _).symm }

/-- Value. The intertwiners from an endomorphism `φ` to an endomorphism `ψ` are the elements `x` of
`A` with `x φ(a) = ψ(a) x` for all `a`. -/
theorem mem_intertwiners_ofEndo (φ ψ : A →ₐ[k] A) (x : A) :
    entry x ∈ (ofEndo φ).intertwiners (ofEndo ψ) ↔ ∀ a, x * φ a = ψ a * x := by
  constructor
  · intro h a
    exact entry_injective ((entry_mul _ _).symm.trans ((h.1 a).trans (entry_mul _ _)))
  · intro h
    refine ⟨fun a => (entry_mul _ _).trans ((congrArg entry (h a)).trans (entry_mul _ _).symm), ?_⟩
    refine (entry_mul _ _).trans (congrArg entry ?_)
    rw [map_one, one_mul]

/-- The endomorphism `(x, y) ↦ (y, x)` of `ℤ × ℤ`. -/
def swap : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ :=
  (AlgHom.snd ℤ ℤ ℤ).prod (AlgHom.fst ℤ ℤ ℤ)

/-- Value. There is no nonzero intertwiner from the identity of `ℤ × ℤ` to the endomorphism that
swaps the two factors. -/
theorem intertwiners_swap :
    (ofEndo (AlgHom.id ℤ (ℤ × ℤ))).intertwiners (ofEndo swap) = ⊥ := by
  rw [eq_bot_iff]
  intro t ht
  have h := (mem_intertwiners_ofEndo (AlgHom.id ℤ (ℤ × ℤ)) swap (t () ())).1 ht (1, 0)
  have h₁ : (t () ()).1 * 1 = 0 * (t () ()).1 := congrArg Prod.fst h
  have h₂ : (t () ()).2 * 0 = 1 * (t () ()).2 := congrArg Prod.snd h
  ext i j
  · exact ((mul_one _).symm.trans h₁).trans (zero_mul _)
  · exact (one_mul _).symm.trans (h₂.symm.trans (mul_zero _))

/-- Property. The matrix `ρ(1)` is an intertwiner from `ρ` to itself. -/
theorem one_mem_intertwiners (ρ : AmplifiedEnd k A) : ρ 1 ∈ ρ.intertwiners ρ :=
  ⟨fun a => by rw [← map_mul, ← map_mul, one_mul, mul_one], by rw [← map_mul, one_mul]⟩

/-- Property. For an intertwiner `t` from `ρ` to `σ`, both `t ρ(1)` and `σ(1) t` are `t`, so that
`ρ(1)` and `σ(1)` are identities for the composition of intertwiners. -/
theorem mul_one_and_one_mul {ρ σ : AmplifiedEnd k A} {t : Matrix σ.index ρ.index A}
    (ht : t ∈ ρ.intertwiners σ) : t * ρ 1 = t ∧ σ 1 * t = t :=
  ⟨(ht.1 1).trans ht.2, ht.2⟩

/-- Property. The composite of two intertwiners is an intertwiner. -/
theorem mul_mem_intertwiners {ρ σ τ : AmplifiedEnd k A} {s : Matrix σ.index ρ.index A}
    {t : Matrix τ.index σ.index A} (hs : s ∈ ρ.intertwiners σ) (ht : t ∈ σ.intertwiners τ) :
    t * s ∈ ρ.intertwiners τ :=
  ⟨fun a => by rw [Matrix.mul_assoc, hs.1, ← Matrix.mul_assoc, ht.1, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, ht.2]⟩

/-- Property. An idempotent intertwiner `P` from `ρ` to itself cuts out the amplified endomorphism
`a ↦ P ρ(a)`. It is not unital, unless `P = 1`. -/
theorem exists_cut (ρ : AmplifiedEnd k A) {P : Matrix ρ.index ρ.index A}
    (hP : P ∈ ρ.intertwiners ρ) (h : P * P = P) :
    ∃ (σ : AmplifiedEnd k A) (e : ρ.index ≃ σ.index), ∀ a i j, σ a (e i) (e j) = (P * ρ a) i j :=
  ⟨{ index := ρ.index
     toHom :=
      { toFun := fun a => P * ρ a
        map_smul' := fun c a => by rw [map_smul, Matrix.mul_smul]; rfl
        map_zero' := by rw [map_zero, Matrix.mul_zero]
        map_add' := fun a b => by rw [map_add, Matrix.mul_add]
        map_mul' := fun a b => by
          rw [← mul_assoc, mul_assoc P (ρ a) P, ← hP.1, ← mul_assoc P P, h, mul_assoc,
            ← map_mul] } }, Equiv.refl _, fun _ _ _ => rfl⟩

/-- Property. Two amplified endomorphisms have a direct sum, with `ρ(a)` and `σ(a)` as the blocks of
its value at `a`. -/
theorem exists_sum (ρ σ : AmplifiedEnd k A) :
    ∃ (τ : AmplifiedEnd k A) (e : ρ.index ⊕ σ.index ≃ τ.index),
      ∀ a i j, τ a (e i) (e j) = Matrix.fromBlocks (ρ a) 0 0 (σ a) i j :=
  ⟨{ index := ρ.index ⊕ σ.index
     toHom :=
      { toFun := fun a => Matrix.fromBlocks (ρ a) 0 0 (σ a)
        map_smul' := fun c a => by
          rw [map_smul, map_smul, MonoidHom.id_apply, Matrix.fromBlocks_smul, smul_zero, smul_zero]
        map_zero' := by rw [map_zero, map_zero, Matrix.fromBlocks_zero]
        map_add' := fun a b => by rw [map_add, map_add, Matrix.fromBlocks_add, add_zero, add_zero]
        map_mul' := fun a b => by
          rw [map_mul, map_mul, Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] } },
    Equiv.refl _, fun _ _ _ => rfl⟩

/-- Property. An amplified endomorphism is linear over the scalars: its value at a scalar `c` is
`c ρ(1)`. -/
theorem map_algebraMap (ρ : AmplifiedEnd k A) (c : k) : ρ (algebraMap k A c) = c • ρ 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]

end Published2.AmplifiedEndSanity
