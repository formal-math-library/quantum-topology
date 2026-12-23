/-
The tensor product of factorizations as a functor on homotopy categories.
-/
import Canon.Algebra.Homology.MatrixFactorization.TensorProduct

/-!
# The tensor product of factorizations as a functor

The tensor product `M ⊗ N` of a factorization of `w₁` and one of `w₂` is functorial in both factors,
and it respects homotopies.

## Main definitions

* `Published3.Factorization.tensorFunctor`: the tensor product as a functor of both factors.
* `Published3.Factorization.tensorHomotopy`: the same on homotopy categories, so that homotopy
  equivalent factorizations have homotopy equivalent tensor products.
-/

universe v u

open CategoryTheory TensorProduct

noncomputable section

namespace Published3.Factorization

variable {R : Type u} [CommRing R] {w₁ w₂ w : R}

/-- The homomorphism `f ⊗ g` of tensor products. -/
def tensorMap (hw : w₁ + w₂ = w) {M M' : Duplex.{v} R w₁} {N N' : Duplex.{v} R w₂} (f : M ⟶ M')
    (g : N ⟶ N') : M.tensorProduct N hw ⟶ M'.tensorProduct N' hw where
  f₀ := (map f.f₀ g.f₀).prodMap (map f.f₁ g.f₁)
  f₁ := (map f.f₀ g.f₁).prodMap (map f.f₁ g.f₀)
  comm₀ := LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₀) × (M.X₁ ⊗[R] N.X₁)) => Prod.ext
    (show map f.f₀ g.f₁ (map .id N.d₀ x.1 + map M.d₁ .id x.2) =
      map .id N'.d₀ (map f.f₀ g.f₀ x.1) + map M'.d₁ .id (map f.f₁ g.f₁ x.2) by
        simp only [map_add, TensorProduct.map_map, f.comm₁, g.comm₀, LinearMap.id_comp,
          LinearMap.comp_id])
    (show map f.f₁ g.f₀ (map M.d₀ .id x.1 + -map .id N.d₁ x.2) =
      map M'.d₀ .id (map f.f₀ g.f₀ x.1) + -map .id N'.d₁ (map f.f₁ g.f₁ x.2) by
        simp only [map_add, map_neg, TensorProduct.map_map, f.comm₀, g.comm₁, LinearMap.id_comp,
          LinearMap.comp_id])
  comm₁ := LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₁) × (M.X₁ ⊗[R] N.X₀)) => Prod.ext
    (show map f.f₀ g.f₀ (map .id N.d₁ x.1 + map M.d₁ .id x.2) =
      map .id N'.d₁ (map f.f₀ g.f₁ x.1) + map M'.d₁ .id (map f.f₁ g.f₀ x.2) by
        simp only [map_add, TensorProduct.map_map, f.comm₁, g.comm₁, LinearMap.id_comp,
          LinearMap.comp_id])
    (show map f.f₁ g.f₁ (map M.d₀ .id x.1 + -map .id N.d₀ x.2) =
      map M'.d₀ .id (map f.f₀ g.f₁ x.1) + -map .id N'.d₀ (map f.f₁ g.f₀ x.2) by
        simp only [map_add, map_neg, TensorProduct.map_map, f.comm₀, g.comm₀, LinearMap.id_comp,
          LinearMap.comp_id])

/-- The tensor product of factorizations as a functor of both factors: it sends `M` and `N` to
`M ⊗ N`, and `f` and `g` to `f ⊗ g`. -/
def tensorFunctor (hw : w₁ + w₂ = w) : Duplex.{v} R w₁ × Duplex.{v} R w₂ ⥤ Duplex.{v} R w where
  obj P := P.1.tensorProduct P.2 hw
  map p := tensorMap hw p.1 p.2
  map_id P := by
    apply Duplex.Hom.ext <;> simp [tensorMap] <;> rfl
  map_comp p q := by
    apply Duplex.Hom.ext <;> simp [tensorMap, TensorProduct.map_comp] <;> rfl

/-- Homotopic homomorphisms of the first factor have homotopic tensor products. -/
theorem homotopic_tensorMap_left (hw : w₁ + w₂ = w) {M M' : Duplex.{v} R w₁} {f f' : M ⟶ M'}
    (h : Duplex.homotopic f f') (N : Duplex.{v} R w₂) :
    Duplex.homotopic (tensorMap hw f (𝟙 N)) (tensorMap hw f' (𝟙 N)) := by
  obtain ⟨h⟩ := h
  have e₀ : f.f₀ = f'.f₀ + (h.h₁ ∘ₗ M.d₀ + M'.d₁ ∘ₗ h.h₀) := by rw [← h.eq₀]; abel
  have e₁ : f.f₁ = f'.f₁ + (h.h₀ ∘ₗ M.d₁ + M'.d₀ ∘ₗ h.h₁) := by rw [← h.eq₁]; abel
  refine ⟨⟨(map h.h₁ .id ∘ₗ .snd R _ _).prod (map h.h₀ .id ∘ₗ .fst R _ _),
    (map h.h₁ .id ∘ₗ .snd R _ _).prod (map h.h₀ .id ∘ₗ .fst R _ _),
    LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₀) × (M.X₁ ⊗[R] N.X₁)) => Prod.ext
      (show map f.f₀ .id x.1 - map f'.f₀ .id x.1 =
        map h.h₁ .id (map M.d₀ .id x.1 + -map .id N.d₁ x.2) +
          (map .id N.d₁ (map h.h₁ .id x.2) + map M'.d₁ .id (map h.h₀ .id x.1)) from ?_)
      (show map f.f₁ .id x.2 - map f'.f₁ .id x.2 =
        map h.h₀ .id (map .id N.d₀ x.1 + map M.d₁ .id x.2) +
          (map M'.d₀ .id (map h.h₁ .id x.2) + -map .id N.d₀ (map h.h₀ .id x.1)) from ?_),
    LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₁) × (M.X₁ ⊗[R] N.X₀)) => Prod.ext
      (show map f.f₀ .id x.1 - map f'.f₀ .id x.1 =
        map h.h₁ .id (map M.d₀ .id x.1 + -map .id N.d₀ x.2) +
          (map .id N.d₀ (map h.h₁ .id x.2) + map M'.d₁ .id (map h.h₀ .id x.1)) from ?_)
      (show map f.f₁ .id x.2 - map f'.f₁ .id x.2 =
        map h.h₀ .id (map .id N.d₁ x.1 + map M.d₁ .id x.2) +
          (map M'.d₀ .id (map h.h₁ .id x.2) + -map .id N.d₁ (map h.h₀ .id x.1)) from ?_)⟩⟩ <;>
  · simp only [e₀, e₁, map_add_left, LinearMap.add_apply, map_add, map_neg, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.comp_id]
    abel

/-- Homotopic homomorphisms of the second factor have homotopic tensor products. -/
theorem homotopic_tensorMap_right (hw : w₁ + w₂ = w) (M : Duplex.{v} R w₁) {N N' : Duplex.{v} R w₂}
    {g g' : N ⟶ N'} (h : Duplex.homotopic g g') :
    Duplex.homotopic (tensorMap hw (𝟙 M) g) (tensorMap hw (𝟙 M) g') := by
  obtain ⟨h⟩ := h
  have e₀ : g.f₀ = g'.f₀ + (h.h₁ ∘ₗ N.d₀ + N'.d₁ ∘ₗ h.h₀) := by rw [← h.eq₀]; abel
  have e₁ : g.f₁ = g'.f₁ + (h.h₀ ∘ₗ N.d₁ + N'.d₀ ∘ₗ h.h₁) := by rw [← h.eq₁]; abel
  refine ⟨⟨(map .id h.h₀).prodMap (-map (.id : M.X₁ →ₗ[R] M.X₁) h.h₁),
    (map .id h.h₁).prodMap (-map (.id : M.X₁ →ₗ[R] M.X₁) h.h₀),
    LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₀) × (M.X₁ ⊗[R] N.X₁)) => Prod.ext
      (show map .id g.f₀ x.1 - map .id g'.f₀ x.1 =
        map .id h.h₁ (map .id N.d₀ x.1 + map M.d₁ .id x.2) +
          (map .id N'.d₁ (map .id h.h₀ x.1) + map M.d₁ .id (-map .id h.h₁ x.2)) from ?_)
      (show map .id g.f₁ x.2 - map .id g'.f₁ x.2 =
        -map .id h.h₀ (map M.d₀ .id x.1 + -map .id N.d₁ x.2) +
          (map M.d₀ .id (map .id h.h₀ x.1) + -map .id N'.d₀ (-map .id h.h₁ x.2)) from ?_),
    LinearMap.ext fun (x : (M.X₀ ⊗[R] N.X₁) × (M.X₁ ⊗[R] N.X₀)) => Prod.ext
      (show map .id g.f₁ x.1 - map .id g'.f₁ x.1 =
        map .id h.h₀ (map .id N.d₁ x.1 + map M.d₁ .id x.2) +
          (map .id N'.d₀ (map .id h.h₁ x.1) + map M.d₁ .id (-map .id h.h₀ x.2)) from ?_)
      (show map .id g.f₀ x.2 - map .id g'.f₀ x.2 =
        -map .id h.h₁ (map M.d₀ .id x.1 + -map .id N.d₀ x.2) +
          (map M.d₀ .id (map .id h.h₁ x.1) + -map .id N'.d₁ (-map .id h.h₀ x.2)) from ?_)⟩⟩ <;>
  · simp only [e₀, e₁, map_add_right, LinearMap.add_apply, map_add, map_neg, TensorProduct.map_map,
      LinearMap.id_comp, LinearMap.comp_id]
    abel

/-- The **tensor product of factorizations as a functor on homotopy categories**: it sends a
factorization `M` of `w₁` and a factorization `N` of `w₂` to `M ⊗ N`, a factorization of `w₁ + w₂`,
and the classes of `f` and `g` to the class of `f ⊗ g`.

See more: khovanov-rozansky-matrix-factorizations-i p.30
See more: dowlin-spectral-sequence-khovanov p.33
Convention: both factors are over one ring `R` and the tensor product is taken over `R`, so nothing is completed; the modules need not be free. -/
def tensorHomotopy (hw : w₁ + w₂ = w) :
    Duplex.HomotopyCategory.{v} R w₁ × Duplex.HomotopyCategory.{v} R w₂ ⥤
      Duplex.HomotopyCategory.{v} R w :=
  CategoryTheory.Quotient.lift₂ _ _ (tensorFunctor hw ⋙ CategoryTheory.Quotient.functor _)
    (fun _ _ _ _ N h => CategoryTheory.Quotient.sound _ (homotopic_tensorMap_left hw h N))
    fun M _ _ _ _ h => CategoryTheory.Quotient.sound _ (homotopic_tensorMap_right hw M h)

end Published3.Factorization
