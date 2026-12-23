import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EckmannHilton

/-!
# Eckmann–Hilton for a unital composition of one category

A monoidal functor `Ψ : D × D ⥤ D` whose restrictions to both axes are the identity makes `D`
braided, turns into the tensor product with the exchange of middle factors by the braiding, and an
associator of `Ψ` which commutes with the tensor product becomes that of the tensor product.

## Main definitions

* `BraidedDualizability.BrTensModel.Axes.braidedCategory`: the braiding.

## Main results

* `BraidedDualizability.BrTensModel.Axes.split_tensorδ`: splitting is monoidal.
* `BraidedDualizability.BrTensModel.Axes.split_assoc`: splitting carries the associator of the
  tensor product to that of `Ψ`.
-/

open CategoryTheory MonoidalCategory Category

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.Axes

universe v u

noncomputable section

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {Ψ : D × D ⥤ D} [Ψ.Monoidal]
  (X : Axes Ψ (𝟭 D) (𝟭 D))

/-- The braiding of a category with a unital composition. -/
@[implicit_reducible]
def braidedCategory : BraidedCategory D where
  braiding := X.commutation
  braiding_naturality_right a _ _ g := by
    simpa using X.commutation_naturality (𝟙 a) g
  braiding_naturality_left f b := by
    simpa using X.commutation_naturality f (𝟙 b)
  hexagon_forward a b c := by
    have h := X.commutation_tensor_right a b c
    change a ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ a at h
    rw [MonoidalCategory.whiskerLeft_id, id_comp, id_whiskerRight, comp_id] at h
    exact (congrArg (fun t ↦ (α_ a b c).hom ≫ t ≫ (α_ b c a).hom) h).trans (by simp)
  hexagon_reverse a b c := by
    have h := X.commutation_tensor_left a b c
    change 𝟙 _ ▷ c ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ c ◁ 𝟙 _ at h
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, id_comp, comp_id] at h
    exact (congrArg (fun t ↦ (α_ a b c).inv ≫ t ≫ (α_ c a b).inv) h).trans (by simp)

/-- Splitting is monoidal for the exchange of middle factors by the inverse braiding. -/
theorem split_tensorδ (a a' b b' : D) :
    letI := X.braidedCategory
    ((X.split a a').hom ⊗ₘ (X.split b b').hom) ≫ μ Ψ ((a, a') : D × D) ((b, b') : D × D) =
      tensorδ a b a' b' ≫ (X.split (a ⊗ b) (a' ⊗ b')).hom := by
  let := X.braidedCategory
  rw [X.split_tensor]
  change tensorMiddleExchange (β_ b a').inv ≫ (𝟙 (a ⊗ b) ⊗ₘ 𝟙 (a' ⊗ b')) ≫ _ = _
  simp [tensorMiddleExchange, tensorδ]

/-- The braiding with the unit on the left. -/
theorem commutation_id_one_left (b : D) :
    (X.commutation (𝟙_ D) b).hom = (λ_ b).hom ≫ (ρ_ b).inv := by
  have h := X.commutation_one_left b
  change 𝟙 _ ▷ b ≫ _ = _ ≫ _ ≫ b ◁ 𝟙 _ at h
  simpa using h

/-- Splitting next to the unit. -/
theorem split_id_one_left (b : D) :
    (X.split (𝟙_ D) b).hom = (λ_ b).hom ≫ (X.right b).hom := by
  have h := X.split_one_left b
  change 𝟙 _ ▷ b ≫ _ = _ at h
  simpa using h

variable (A : ∀ x y z : D, Ψ.obj (Ψ.obj (x, y), z) ≅ Ψ.obj (x, Ψ.obj (y, z)))

/-- Splitting carries the associator of the tensor product to an associator of `Ψ` which is natural,
commutes with tensor products and is trivial on the axes. -/
theorem split_assoc
    (hnat : ∀ {x x' y y' z z' : D} (f : x ⟶ x') (g : y ⟶ y') (e : z ⟶ z'),
      Ψ.map (Ψ.map (f ×ₘ g) ×ₘ e) ≫ (A x' y' z').hom =
        (A x y z).hom ≫ Ψ.map (f ×ₘ Ψ.map (g ×ₘ e)))
    (hmul : ∀ a a' b b' c c' : D,
      μ Ψ ((Ψ.obj (a, b), c) : D × D) ((Ψ.obj (a', b'), c') : D × D) ≫
          Ψ.map (μ Ψ ((a, b) : D × D) ((a', b') : D × D) ×ₘ 𝟙 (c ⊗ c')) ≫
            (A (a ⊗ a') (b ⊗ b') (c ⊗ c')).hom =
        ((A a b c).hom ⊗ₘ (A a' b' c').hom) ≫
          μ Ψ ((a, Ψ.obj (b, c)) : D × D) ((a', Ψ.obj (b', c')) : D × D) ≫
            Ψ.map (𝟙 (a ⊗ a') ×ₘ μ Ψ ((b, c) : D × D) ((b', c') : D × D)))
    (hl : ∀ x y : D, (X.left (Ψ.obj (x, y))).hom ≫ (A x y (𝟙_ D)).hom =
      Ψ.map (𝟙 x ×ₘ (X.left y).hom))
    (hr : ∀ y z : D, Ψ.map ((X.right y).hom ×ₘ 𝟙 z) ≫ (A (𝟙_ D) y z).hom =
      (X.right (Ψ.obj (y, z))).hom)
    (x y z : D) :
    (X.split x y).hom ▷ z ≫ (X.split (Ψ.obj (x, y)) z).hom ≫ (A x y z).hom =
      (α_ x y z).hom ≫ x ◁ (X.split y z).hom ≫ (X.split x (Ψ.obj (y, z))).hom := by
  let rz := (X.right z).hom
  have hε : (X.right (𝟙_ D)).hom = ε Ψ := (id_comp _).symm.trans X.right_unit
  -- the second axis of the composite of three
  have hz : rz ≫ Ψ.map (ε Ψ ×ₘ 𝟙 z) ≫ (A (𝟙_ D) (𝟙_ D) z).hom =
      rz ≫ Ψ.map (𝟙 (𝟙_ D) ×ₘ rz) := by
    rw [← hε]
    exact (congrArg (rz ≫ ·) (hr (𝟙_ D) z)).trans (X.right_naturality rz)
  -- the associator after splitting, on the product of the two axes
  have hμ : μ Ψ ((Ψ.obj (x, y), 𝟙_ D) : D × D) ((𝟙_ D, z) : D × D) ≫
      Ψ.map ((ρ_ (Ψ.obj (x, y))).hom ×ₘ (λ_ z).hom) =
      (𝟙 _ ⊗ₘ Ψ.map (ε Ψ ×ₘ 𝟙 z)) ≫
        μ Ψ ((Ψ.obj (x, y), 𝟙_ D) : D × D) ((Ψ.obj (𝟙_ D, 𝟙_ D), z) : D × D) ≫
          Ψ.map (μ Ψ ((x, y) : D × D) ((𝟙_ D, 𝟙_ D) : D × D) ×ₘ 𝟙 (𝟙_ D ⊗ z)) ≫
            Ψ.map (Ψ.map ((ρ_ x).hom ×ₘ (ρ_ y).hom) ×ₘ (λ_ z).hom) := by
    have hu : (ρ_ (Ψ.obj (x, y))).hom = Ψ.obj (x, y) ◁ ε Ψ ≫
        μ Ψ ((x, y) : D × D) ((𝟙_ D, 𝟙_ D) : D × D) ≫ Ψ.map ((ρ_ x).hom ×ₘ (ρ_ y).hom) :=
      Functor.LaxMonoidal.right_unitality Ψ ((x, y) : D × D)
    rw [← CategoryTheory.Functor.map_id]
    erw [μ_natural_assoc]
    rw [← Ψ.map_comp, ← Ψ.map_comp, hu]
    congr 2
    ext <;> simp
  have h₁ : (X.split (Ψ.obj (x, y)) z).hom ≫ (A x y z).hom =
      (𝟙 (Ψ.obj (x, y)) ⊗ₘ rz) ≫ μ Ψ ((x, y) : D × D) ((𝟙_ D, z) : D × D) ≫
        Ψ.map ((ρ_ x).hom ×ₘ (X.split y z).hom) := by
    rw [split_hom, assoc, assoc, reassoc_of% hμ, hnat (ρ_ x).hom (ρ_ y).hom (λ_ z).hom,
      reassoc_of% (hmul x (𝟙_ D) y (𝟙_ D) (𝟙_ D) z), tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, comp_id, hl, assoc, hz, ← id_comp (Ψ.map (𝟙 x ×ₘ _)),
      ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, ← Ψ.map_comp, ← Ψ.map_comp]
    congr 3
    ext
    · simp
    · simp [split_hom, rz]
  -- splitting of the product of the first two factors with the axis
  have h₂ : ((X.split x y).hom ⊗ₘ rz) ≫ μ Ψ ((x, y) : D × D) ((𝟙_ D, z) : D × D) =
      (x ⊗ y) ◁ (λ_ z).inv ≫ tensorMiddleExchange (X.commutation (𝟙_ D) y).inv ≫
        (X.split (x ⊗ 𝟙_ D) (y ⊗ z)).hom := by
    have h := X.split_tensor x (𝟙_ D) y z
    change _ = _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ at h
    rw [id_tensorHom_id, id_comp] at h
    rw [← h, split_id_one_left, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp,
      Iso.inv_hom_id_assoc]
  rw [h₁, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_id, id_comp, reassoc_of% h₂,
    ← split_naturality]
  have hc : (X.commutation (𝟙_ D) y).inv = (ρ_ y).hom ≫ (λ_ y).inv := by
    rw [← cancel_epi (X.commutation (𝟙_ D) y).hom, Iso.hom_inv_id, commutation_id_one_left]
    simp
  rw [hc]
  have n := X.split_naturality (𝟙 x) (X.split y z).hom
  simp [tensorMiddleExchange, tensorHom_def]

end

end BraidedDualizability.BrTensModel.Axes
