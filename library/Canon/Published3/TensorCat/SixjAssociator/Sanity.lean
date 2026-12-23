import Canon.Published3.TensorCat.SixjAssociator
import Canon.Published3.TensorCat.SixjProductMap.Sanity
import Canon.Published3.TensorCat.SixjSymbols.Sanity

/-!
# Tests for the associativity isomorphism of a system of 6j-symbols

* `Values`: the isomorphism on pure tensors; for three semions it is `-1`.
* `Laws`: it is a natural isomorphism and satisfies the pentagon equation.
-/

namespace Published3.SixjAssociatorSanity

universe u w

open CategoryTheory TensorProduct SixjSymbols SixjSymbolsSanity SixjProductMapSanity

noncomputable section

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

section Generators

theorem comp_apply {A B C : D.Cat} (f : A ⟶ B) (g : B ⟶ C) (a : M) :
    (f ≫ g) a = g a ∘ₗ f a :=
  rfl

theorem id_apply (A : D.Cat) (a : M) : (𝟙 A : A ⟶ A) a = LinearMap.id :=
  rfl

/-- The associativity isomorphism on pure tensors: the left tree `(e, ξ, η)` goes to the sum of
the right trees with the 6j-symbols as coefficients. -/
theorem associatorHom_split (A B C : D.Cat) {a b c e u : M} (ξ : D.V a b e) (η : D.V e c u)
    (x : A.space a) (y : B.space b) (z : C.space c) :
    associatorHom A B C u (split η (split ξ (x ⊗ₜ y) ⊗ₜ z)) =
      ∑ r : Σ f, D.V a f u × D.V b c f, D.F a b c u ⟨e, ξ, η⟩ r •
        split r.2.1 (x ⊗ₜ split (A := B) (B := C) r.2.2 (y ⊗ₜ z)) := by
  rw [associatorHom, desc_split, TensorProduct.lift.tmul, desc_split]
  simp [LinearMap.sum_apply]

theorem associatorInv_split (A B C : D.Cat) {a b c f u : M} (ξ : D.V a f u) (η : D.V b c f)
    (x : A.space a) (y : B.space b) (z : C.space c) :
    associatorInv A B C u (split ξ (x ⊗ₜ split η (y ⊗ₜ z))) =
      ∑ l : Σ e, D.V a b e × D.V e c u, D.Finv a b c u ⟨f, ξ, η⟩ l •
        split l.2.2 (split (A := A) (B := B) l.2.1 (x ⊗ₜ y) ⊗ₜ z) := by
  rw [associatorInv, desc_split, TensorProduct.lift.tmul, LinearMap.flip_apply, desc_split]
  simp [LinearMap.sum_apply]

/-- In the semion category the associativity isomorphism of three semions is `-1`: it sends
`(x ⊗ y) ⊗ z` to `-(x ⊗ (y ⊗ z))`. -/
theorem associatorHom_semion (A B C : (ofFusionTheory FusionTheory.BasicTest.semion).Cat)
    (ξ : (ofFusionTheory FusionTheory.BasicTest.semion).V (-1) (-1) 1)
    (η : (ofFusionTheory FusionTheory.BasicTest.semion).V 1 (-1) (-1))
    (ξ' : (ofFusionTheory FusionTheory.BasicTest.semion).V (-1) 1 (-1))
    (x : A.space (-1)) (y : B.space (-1)) (z : C.space (-1)) :
    associatorHom A B C (-1) (split η (split ξ (x ⊗ₜ y) ⊗ₜ z)) =
      -split ξ' (x ⊗ₜ split (A := B) (B := C) ξ (y ⊗ₜ z)) := by
  rw [associatorHom_split, Fintype.sum_eq_single ⟨1, ξ', ξ⟩]
  · change Anyon.semionF (-1) (-1) (-1) (-1) 1 1 • _ = _
    rw [Anyon.semionF, if_pos (by decide), neg_one_smul]
  · rintro ⟨f, ⟨h⟩, ⟨h'⟩⟩ hr
    have hf : f = 1 := h'.symm.trans (by decide)
    subst hf
    exact absurd rfl hr

end Generators

section Laws

/-- The associativity isomorphism followed by its inverse is the identity. -/
theorem associatorHom_comp_associatorInv (A B C : D.Cat) :
    associatorHom A B C ≫ associatorInv A B C = 𝟙 _ := by
  refine funext fun u => split_ext₃ fun a b c e ξ η x y z => ?_
  rw [comp_apply, id_apply, LinearMap.comp_apply, LinearMap.id_apply, associatorHom_split, map_sum]
  simp only [map_smul, associatorInv_split, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h := D.F_mul_Finv a b c u ⟨e, ξ, η⟩
  simp only [h]
  simp

/-- The inverse of the associativity isomorphism followed by the isomorphism is the identity. -/
theorem associatorInv_comp_associatorHom (A B C : D.Cat) :
    associatorInv A B C ≫ associatorHom A B C = 𝟙 _ := by
  refine funext fun u => split_ext₃' fun a b c e ξ η x y z => ?_
  rw [comp_apply, id_apply, LinearMap.comp_apply, LinearMap.id_apply, associatorInv_split, map_sum]
  simp only [map_smul, associatorHom_split, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h := D.Finv_mul_F a b c u ⟨e, ξ, η⟩
  simp only [h]
  simp

theorem associatorHom_naturality {A A' B B' C C' : D.Cat} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') :
    tensorHom (tensorHom f g) h ≫ associatorHom A' B' C' =
      associatorHom A B C ≫ tensorHom f (tensorHom g h) :=
  funext fun u => split_ext₃ fun a b c e ξ η x y z => by
    rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      tensorHom_split, tensorHom_split, associatorHom_split, associatorHom_split, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, tensorHom_split, tensorHom_split]

/-- Reordering of a sum over trees with four leaves that are reached by three F-moves. -/
theorem sum_three_moves {N ρ σ τ : Type*} [AddCommMonoid N] [Fintype ρ] [Fintype σ] [Fintype τ]
    {α : σ → Type*} {β : ρ → σ → Type*} {γ : σ → τ → Type*} {δ : τ → Type*}
    [∀ s, Fintype (α s)] [∀ r s, Fintype (β r s)] [∀ s t, Fintype (γ s t)] [∀ t, Fintype (δ t)]
    (f : ∀ (r : ρ) (s : σ) (t : τ), α s → β r s → γ s t → δ t → N) :
    (∑ r : ρ, ∑ r' : Σ s, α s × β r s, ∑ r'' : Σ t, γ r'.1 t × δ t,
      f r r'.1 r''.1 r'.2.1 r'.2.2 r''.2.1 r''.2.2) =
    ∑ s, ∑ t, ∑ a : α s, ∑ b : γ s t, ∑ c : δ t, ∑ r, ∑ j : β r s, f r s t a j b c := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s))) (t := (Finset.univ : Finset τ))]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (α s))) (t := (Finset.univ : Finset τ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s)))
    (t := (Finset.univ : Finset (γ s t)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (β _ s)))
    (t := (Finset.univ : Finset (δ t)))]
  rw [Finset.sum_comm]

/-- Reordering of a sum over trees with four leaves that are reached by two F-moves. -/
theorem sum_two_moves {N σ τ : Type*} [AddCommMonoid N] [Fintype σ] [Fintype τ]
    {α : σ → Type*} {β : τ → Type*} {γ : σ → τ → Type*} {δ : τ → Type*}
    [∀ s, Fintype (α s)] [∀ s, Fintype (β s)] [∀ s t, Fintype (γ s t)] [∀ t, Fintype (δ t)]
    (f : ∀ (s : σ) (t : τ), α s → β t → γ s t → δ t → N) :
    (∑ r : Σ t, β t × δ t, ∑ r' : Σ s, α s × γ s r.1, f r'.1 r.1 r'.2.1 r.2.1 r'.2.2 r.2.2) =
    ∑ s, ∑ t, ∑ a : α s, ∑ b : γ s t, ∑ c : δ t, ∑ g : β t, f s t a g b c := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset σ))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t))) (t := (Finset.univ : Finset σ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t)))
    (t := (Finset.univ : Finset (α s)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (δ t)))
    (t := (Finset.univ : Finset (γ s t)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

/-- The pentagon equation of the associativity isomorphisms. -/
theorem associatorHom_pentagon (A B C E : D.Cat) :
    tensorHom (associatorHom A B C) (𝟙 E) ≫ associatorHom A (tensorObj B C) E ≫
        tensorHom (𝟙 A) (associatorHom B C E) =
      associatorHom (tensorObj A B) C E ≫ associatorHom A B (tensorObj C E) :=
  funext fun u => split_ext₄ fun a b c d p q ξ η ζ x y z w => by
    have hL : (tensorHom (associatorHom A B C) (𝟙 E) ≫ associatorHom A (tensorObj B C) E ≫
        tensorHom (𝟙 A) (associatorHom B C E)) u
          (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w)) =
        ∑ r : Σ r, D.V a r q × D.V b c r, ∑ r' : Σ s, D.V a s u × D.V r.1 d s,
          ∑ r'' : Σ t, D.V b t r'.1 × D.V c d t,
            (D.F a b c q ⟨p, ξ, η⟩ r * D.F a r.1 d u ⟨q, r.2.1, ζ⟩ r' *
              D.F b c d r'.1 ⟨r.1, r.2.2, r'.2.2⟩ r'') •
            split r'.2.1 (x ⊗ₜ split r''.2.1 (y ⊗ₜ split (A := C) (B := E) r''.2.2 (z ⊗ₜ w))) := by
      rw [comp_apply, comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        tensorHom_split, associatorHom_split, id_apply, LinearMap.id_apply,
        TensorProduct.sum_tmul]
      simp only [map_sum, ← TensorProduct.smul_tmul', map_smul, associatorHom_split,
        tensorHom_split, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum,
        smul_smul, id_apply, LinearMap.id_apply]
    have hR : (associatorHom (tensorObj A B) C E ≫ associatorHom A B (tensorObj C E)) u
          (split ζ (split η (split ξ (x ⊗ₜ y) ⊗ₜ z) ⊗ₜ w)) =
        ∑ r : Σ t, D.V p t u × D.V c d t, ∑ r' : Σ s, D.V a s u × D.V b r.1 s,
          (D.F p c d u ⟨q, η, ζ⟩ r * D.F a b r.1 u ⟨p, ξ, r.2.1⟩ r') •
          split r'.2.1 (x ⊗ₜ split r'.2.2 (y ⊗ₜ split (A := C) (B := E) r.2.2 (z ⊗ₜ w))) := by
      rw [comp_apply, LinearMap.comp_apply, associatorHom_split]
      simp only [map_sum, map_smul, associatorHom_split, Finset.smul_sum, smul_smul]
    rw [hL, hR]
    refine (sum_three_moves (α := fun s => D.V a s u)
      (β := fun (r : Σ r, D.V a r q × D.V b c r) s => D.V r.1 d s)
      (γ := fun s t => D.V b t s) (δ := fun t => D.V c d t) fun r s t a' j b' c' =>
        (D.F a b c q ⟨p, ξ, η⟩ r * D.F a r.1 d u ⟨q, r.2.1, ζ⟩ ⟨s, a', j⟩ *
          D.F b c d s ⟨r.1, r.2.2, j⟩ ⟨t, b', c'⟩) •
        split a' (x ⊗ₜ split b' (y ⊗ₜ split (A := C) (B := E) c' (z ⊗ₜ w)))).trans
      (Eq.trans ?_ (sum_two_moves (α := fun s => D.V a s u) (β := fun t => D.V p t u)
        (γ := fun s t => D.V b t s) (δ := fun t => D.V c d t) fun s t a' g b' c' =>
        (D.F p c d u ⟨q, η, ζ⟩ ⟨t, g, c'⟩ * D.F a b t u ⟨p, ξ, g⟩ ⟨s, a', b'⟩) •
        split a' (x ⊗ₜ split b' (y ⊗ₜ split (A := C) (B := E) c' (z ⊗ₜ w)))).symm)
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun c' _ => ?_
    simp only [← Finset.sum_smul]
    rw [D.pentagon a b c d u p q s t ξ η ζ a' b' c', Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]

end Laws

end

end Published3.SixjAssociatorSanity
