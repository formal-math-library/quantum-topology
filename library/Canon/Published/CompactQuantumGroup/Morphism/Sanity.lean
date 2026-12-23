import Canon.Lemmas.QuantumGroup.CompactMatrix.Isomorphism
import Canon.Lemmas.QuantumGroup.Corep.AbelianGroupMatrices
import Canon.Published.CompactQuantumGroup.Morphism

/-!
# Tests for morphisms of compact matrix quantum groups

Morphisms compose, are determined by the fundamental matrix, and are isomorphisms when they are
bijective. Between finite abelian groups the pullback of functions along a map is a morphism exactly
when the map is a homomorphism.
-/

noncomputable section

namespace Published.CompactQuantumGroup.MorphismSanity

open CStarMinTensor CompactMatrixQuantumGroup CompactMatrixQuantumGroup.AbelianGroup
open scoped TensorProduct

universe u v w

variable {n m l : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{v} m}
  {K : CompactMatrixQuantumGroup.{w} l}

/-- The identity is a morphism, for every quantum group. -/
theorem exists_id (G : CompactMatrixQuantumGroup.{u} n) :
    ∃ φ : Morphism G G, ∀ a, φ.toStarAlgHom a = a :=
  ⟨⟨StarAlgHom.id ℂ _, fun _ _ _ _ h => h⟩, fun _ => rfl⟩

/-- Morphisms can be composed. -/
theorem exists_comp (φ : Morphism G H) (ψ : Morphism H K) :
    ∃ χ : Morphism G K, ∀ a, χ.toStarAlgHom a = ψ.toStarAlgHom (φ.toStarAlgHom a) :=
  ⟨⟨ψ.toStarAlgHom.comp φ.toStarAlgHom, fun a k b c h =>
    ψ.comul_apply _ k _ _ (φ.comul_apply a k b c h)⟩, fun _ => rfl⟩

/-- A `*`-homomorphism is a morphism as soon as it intertwines the comultiplications on the entries
of the fundamental matrix. -/
theorem exists_of_fund (φ : G.coefficientAlgebra →⋆ₐ[ℂ] H.coefficientAlgebra)
    (hφ : ∀ i j, H.comul (φ (fundCoefficient G i j)) =
      ∑ k, tmul (φ (fundCoefficient G i k) : H.carrier) (φ (fundCoefficient G k j) : H.carrier)) :
    ∃ ψ : Morphism G H, ψ.toStarAlgHom = φ := by
  refine ⟨⟨φ, fun a k b c h => ?_⟩, rfl⟩
  obtain ⟨x, hx, hx'⟩ := exists_coefficientTensor_eq φ hφ a
  have : x = ∑ i, b i ⊗ₜ c i := coefficientTensor_injective (by
    simp only [hx, map_sum, coefficientTensor_tmul, h])
  rw [this] at hx'
  simp only [map_sum, Algebra.TensorProduct.map_tmul, coefficientTensor_tmul] at hx'
  exact hx'.symm

/-- Isomorphic quantum groups are those with a morphism that is bijective. -/
theorem isIsomorphic_iff : IsIsomorphic G H ↔
    ∃ φ : Morphism G H, Function.Bijective φ.toStarAlgHom := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨⟨φ.toStarAlgHom, hφ⟩, EquivLike.bijective φ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨StarAlgEquiv.ofBijective φ.toStarAlgHom hφ, φ.comul_apply⟩

/-- A morphism is determined by its values on the entries of the fundamental matrix. -/
theorem ext_fund {φ ψ : Morphism G H} (h : ∀ i j,
    φ.toStarAlgHom (fundCoefficient G i j) = ψ.toStarAlgHom (fundCoefficient G i j)) : φ = ψ := by
  refine Morphism.ext (StarAlgHom.ext_adjoin fun x hx => ?_)
  obtain ⟨p, hp⟩ := hx
  have hx : x = fundCoefficient G p.1 p.2 := Subtype.ext hp.symm
  exact hx ▸ h p.1 p.2

section Groups

variable {A B : Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B]
  [AddCommGroup B]

/-- A group-like function on a finite group is multiplicative. -/
theorem map_add_of_groupLike {f : A → ℂ} (hf : groupComul f = tmul f f) (x y : A) :
    f (x + y) = f x * f y := by
  have e := pointValue_add (v := Matrix.of fun (_ _ : Fin 1) => f) (fun i j => by
    simpa using hf) x y
  have e' := congrFun (congrFun e 0) 0
  simpa [pointValue, Matrix.mul_apply] using e'

variable (χ : Fin n → AddChar A ℂ) (hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h)
  (ψ : Fin m → AddChar B ℂ) (hψ : ∀ g h, g ≠ h → ∃ i, ψ i g ≠ ψ i h)

/-- Every function on a finite abelian group is a coefficient. -/
theorem mem_coefficientAlgebra (f : A → ℂ) : f ∈ (ofFiniteAbelian χ hχ).coefficientAlgebra :=
  mem_of_separating _ (fun g h hgh => by
    obtain ⟨i, hi⟩ := hχ g h hgh
    refine ⟨χ i, ?_, hi⟩
    rw [← Matrix.diagonal_apply_eq (fun i => (χ i : A → ℂ)) i]
    exact (fundCoefficient (ofFiniteAbelian χ hχ) i i).2) f

/-- Functions on a finite abelian group `B` can be pulled back along any map `f` to functions on
`A`. -/
theorem exists_pullback (f : A → B) :
    ∃ φ : (ofFiniteAbelian ψ hψ).coefficientAlgebra →⋆ₐ[ℂ]
        (ofFiniteAbelian χ hχ).coefficientAlgebra,
      ∀ a (x : A), ((φ a).1 : A → ℂ) x = (a.1 : B → ℂ) (f x) :=
  ⟨{  toFun a := ⟨fun x => (a.1 : B → ℂ) (f x), mem_coefficientAlgebra χ hχ _⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl
      map_star' _ := rfl }, fun _ _ => rfl⟩

/-- **Homomorphisms of groups.** For finite abelian groups, the pullback of functions along a map
is a morphism exactly when the map is a homomorphism of groups. -/
theorem exists_pullback_iff (f : A → B) :
    (∃ φ : Morphism (ofFiniteAbelian ψ hψ) (ofFiniteAbelian χ hχ),
      ∀ a (x : A), ((φ.toStarAlgHom a).1 : A → ℂ) x = (a.1 : B → ℂ) (f x)) ↔
        ∀ x y, f (x + y) = f x + f y := by
  constructor
  · rintro ⟨φ, hφ⟩ x y
    by_contra hne
    obtain ⟨i, hi⟩ := hψ _ _ hne
    refine hi (Eq.trans ?_ (AddChar.map_add_eq_mul _ _ _).symm)
    let a : (ofFiniteAbelian ψ hψ).coefficientAlgebra :=
      ⟨(ψ i : B → ℂ), mem_coefficientAlgebra ψ hψ _⟩
    have ha : ((φ.toStarAlgHom a).1 : A → ℂ) = fun x => ψ i (f x) := funext (hφ a)
    have h := φ.comul_apply a 1 (fun _ => a) (fun _ => a) (by
      rw [Fin.sum_univ_one]
      exact groupComul_character (ψ i))
    rw [Fin.sum_univ_one] at h
    have h' : groupComul (fun x => ψ i (f x)) = tmul (fun x => ψ i (f x)) fun x => ψ i (f x) := by
      rw [← ha]
      exact h
    exact map_add_of_groupLike h' x y
  · intro hf
    obtain ⟨φ, hφ⟩ := exists_pullback χ hχ ψ hψ f
    have e : ∀ i j, ((φ (fundCoefficient _ i j)).1 : A → ℂ) =
        functionMatrix (fun x => Matrix.diagonal fun i => ψ i (f x)) i j := by
      intro i j
      funext x
      refine (hφ _ x).trans ?_
      change (Matrix.diagonal (fun i => (ψ i : B → ℂ)) i j) (f x) =
        Matrix.diagonal (fun i => ψ i (f x)) i j
      by_cases hij : i = j
      · rw [hij, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Pi.zero_apply]
    have h := groupComul_functionMatrix (ρ := fun x => Matrix.diagonal fun i => ψ i (f x))
      (fun x y => by
        rw [hf, Matrix.diagonal_mul_diagonal]
        simp only [AddChar.map_add_eq_mul])
    simp only [← e] at h
    obtain ⟨φ', hφ'⟩ := exists_of_fund φ h
    exact ⟨φ', fun a x => by rw [hφ', hφ]⟩

end Groups

/-- For the cyclic group of order four the translation by `1` induces an automorphism of the
`*`-algebra of coefficients, the functions on four points, which is not a morphism. -/
theorem exists_not_morphism :
    ∃ f : cyclicFour.coefficientAlgebra →⋆ₐ[ℂ] cyclicFour.coefficientAlgebra,
      ∀ φ : Morphism cyclicFour cyclicFour, φ.toStarAlgHom ≠ f := by
  obtain ⟨f, hf⟩ := exists_pullback _ quarterChar_separates _ quarterChar_separates fun j => j + 1
  refine ⟨f, fun φ hφ => ?_⟩
  have h := (exists_pullback_iff _ quarterChar_separates _ quarterChar_separates fun j => j + 1).1
    ⟨φ, fun a x => by rw [hφ, hf]⟩ 0 0
  exact absurd h (by decide)

end Published.CompactQuantumGroup.MorphismSanity

end
