import Canon.Topology.Knot.Khovanov.Invariance.TriplePoint

namespace CategoryTheory.CommCube

open MonoidalCategory

universe u v w

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] {I₁ I₂ : Type v}

/-- Adding `inl a` to `T₁ ⊔ T₂` gives `(T₁ ∪ {a}) ⊔ T₂`. -/
theorem insert_inl_disjSum [DecidableEq I₁] [DecidableEq I₂] (T₁ : Finset I₁) (T₂ : Finset I₂)
    (a : I₁) : insert (Sum.inl a) (T₁.disjSum T₂) = (insert a T₁).disjSum T₂ := by
  ext (x | x) <;> simp

/-- Adding `inr b` to `T₁ ⊔ T₂` gives `T₁ ⊔ (T₂ ∪ {b})`. -/
theorem insert_inr_disjSum [DecidableEq I₁] [DecidableEq I₂] (T₁ : Finset I₁) (T₂ : Finset I₂)
    (b : I₂) : insert (Sum.inr b) (T₁.disjSum T₂) = T₁.disjSum (insert b T₂) := by
  ext (x | x) <;> simp

/-- The printed form of the external tensor product: an `(I₁ ⊔ I₂)`-cube `X` is `V ⊠ W` as
printed when `X(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)` for all `T₁ ⊂ I₁`, `T₂ ⊂ I₂`, and the structure maps
are the obvious ones: along the edge adding `a ∈ I₁` it is `ξ_a ⊗ id`, along the edge adding
`b ∈ I₂` it is `id ⊗ ξ_b`, each read through these identifications of the values.
See more: Khovanov, A functor-valued invariant of tangles, §3.3, unnumbered. -/
def IsPrintedBoxTensor [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) (X : CommCube (I₁ ⊕ I₂) S) : Prop :=
  ∃ hobj : ∀ (T₁ : Finset I₁) (T₂ : Finset I₂), X.obj (T₁.disjSum T₂) = V.obj T₁ ⊗ W.obj T₂,
    (∀ (T₁ : Finset I₁) (T₂ : Finset I₂) (a : I₁),
      X.structureMap (T₁.disjSum T₂) (Sum.inl a) =
        eqToHom (hobj T₁ T₂) ≫ (V.structureMap T₁ a ⊗ₘ 𝟙 (W.obj T₂)) ≫
          eqToHom ((hobj (insert a T₁) T₂).symm.trans
            (congrArg X.obj (insert_inl_disjSum T₁ T₂ a).symm))) ∧
    ∀ (T₁ : Finset I₁) (T₂ : Finset I₂) (b : I₂),
      X.structureMap (T₁.disjSum T₂) (Sum.inr b) =
        eqToHom (hobj T₁ T₂) ≫ (𝟙 (V.obj T₁) ⊗ₘ W.structureMap T₂ b) ≫
          eqToHom ((hobj T₁ (insert b T₂)).symm.trans
            (congrArg X.obj (insert_inr_disjSum T₁ T₂ b).symm))

/-- The value of `V ⊠ W` at any `T ⊂ I₁ ⊔ I₂` is `V(T ∩ I₁) ⊗ W(T ∩ I₂)`. -/
theorem boxTensor_obj (V : CommCube I₁ S) (W : CommCube I₂ S) (T : Finset (I₁ ⊕ I₂)) :
    (boxTensor V W).obj T = V.obj T.toLeft ⊗ W.obj T.toRight :=
  rfl

/-- The value of `V ⊠ W` at `T₁ ⊔ T₂` is `V(T₁) ⊗ W(T₂)`. -/
theorem boxTensor_obj_disjSum (V : CommCube I₁ S) (W : CommCube I₂ S) (T₁ : Finset I₁)
    (T₂ : Finset I₂) : (boxTensor V W).obj (T₁.disjSum T₂) = V.obj T₁ ⊗ W.obj T₂ := by
  rw [boxTensor_obj, Finset.toLeft_disjSum, Finset.toRight_disjSum]

/-- A map of `V ⊠ W` along `A ⊂ B` is `V(A ∩ I₁ ⊂ B ∩ I₁) ▷ W(A ∩ I₂)` followed by
`V(B ∩ I₁) ◁ W(A ∩ I₂ ⊂ B ∩ I₂)`. -/
theorem boxTensor_map (V : CommCube I₁ S) (W : CommCube I₂ S) {A B : Finset (I₁ ⊕ I₂)}
    (f : A ⟶ B) :
    (boxTensor V W).map f =
      (V.map (homOfLE (Finset.toLeft_monotone (leOfHom f))) ▷ W.obj A.toRight ≫
        V.obj B.toLeft ◁ W.map (homOfLE (Finset.toRight_monotone (leOfHom f))) :
        V.obj A.toLeft ⊗ W.obj A.toRight ⟶ V.obj B.toLeft ⊗ W.obj B.toRight) := by
  simp [boxTensor]
  rfl

/-- A map of `V ⊠ W` along `A ⊂ B` is the tensor product of the maps of `V` and of `W` along the
parts of `A ⊂ B` in `I₁` and in `I₂`, read through any identifications of these parts. -/
theorem boxTensor_map_homOfLE (V : CommCube I₁ S) (W : CommCube I₂ S)
    {A B : Finset (I₁ ⊕ I₂)} (hAB : A ≤ B) {A₁ B₁ : Finset I₁} {A₂ B₂ : Finset I₂}
    (h₁ : A.toLeft = A₁) (h₂ : B.toLeft = B₁) (h₃ : A.toRight = A₂) (h₄ : B.toRight = B₂)
    (hl : A₁ ≤ B₁) (hr : A₂ ≤ B₂) :
    (boxTensor V W).map (homOfLE hAB) =
      eqToHom (by rw [boxTensor_obj, h₁, h₃]) ≫ (V.map (homOfLE hl) ⊗ₘ W.map (homOfLE hr)) ≫
        eqToHom (by rw [boxTensor_obj, h₂, h₄]) := by
  subst h₁ h₂ h₃ h₄
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, tensorHom_def]
  exact boxTensor_map V W (homOfLE hAB)

/-- The structure map of `V ⊠ W` along the edge adding `inl a` to `T₁ ⊔ T₂` is `ξ_a ⊗ id`, read
through `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)` and `(V ⊠ W)(T₁a ⊔ T₂) = V(T₁a) ⊗ W(T₂)`. -/
theorem boxTensor_structureMap_inl [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) (T₁ : Finset I₁) (T₂ : Finset I₂) (a : I₁) :
    (boxTensor V W).structureMap (T₁.disjSum T₂) (Sum.inl a) =
      eqToHom (boxTensor_obj_disjSum V W T₁ T₂) ≫
        (V.structureMap T₁ a ⊗ₘ 𝟙 (W.obj T₂)) ≫
          eqToHom ((boxTensor_obj_disjSum V W (insert a T₁) T₂).symm.trans
            (congrArg (boxTensor V W).obj (insert_inl_disjSum T₁ T₂ a).symm)) := by
  rw [structureMap, boxTensor_map_homOfLE V W _ (Finset.toLeft_disjSum (t := T₂))
    (by rw [Finset.toLeft_insert_inl, Finset.toLeft_disjSum])
    (Finset.toRight_disjSum (s := T₁))
    (by rw [Finset.toRight_insert_inl, Finset.toRight_disjSum])
    (Finset.subset_insert a T₁) le_rfl]
  simp [structureMap]

/-- The structure map of `V ⊠ W` along the edge adding `inr b` to `T₁ ⊔ T₂` is `id ⊗ ξ_b`, read
through `(V ⊠ W)(T₁ ⊔ T₂) = V(T₁) ⊗ W(T₂)` and `(V ⊠ W)(T₁ ⊔ T₂b) = V(T₁) ⊗ W(T₂b)`. -/
theorem boxTensor_structureMap_inr [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) (T₁ : Finset I₁) (T₂ : Finset I₂) (b : I₂) :
    (boxTensor V W).structureMap (T₁.disjSum T₂) (Sum.inr b) =
      eqToHom (boxTensor_obj_disjSum V W T₁ T₂) ≫
        (𝟙 (V.obj T₁) ⊗ₘ W.structureMap T₂ b) ≫
          eqToHom ((boxTensor_obj_disjSum V W T₁ (insert b T₂)).symm.trans
            (congrArg (boxTensor V W).obj (insert_inr_disjSum T₁ T₂ b).symm)) := by
  rw [structureMap, boxTensor_map_homOfLE V W _ (Finset.toLeft_disjSum (t := T₂))
    (by rw [Finset.toLeft_insert_inr, Finset.toLeft_disjSum])
    (Finset.toRight_disjSum (s := T₁))
    (by rw [Finset.toRight_insert_inr, Finset.toRight_disjSum])
    le_rfl (Finset.subset_insert b T₂)]
  simp [structureMap]

/-- `V ⊠ W` is the external tensor product as printed: values `V(T₁) ⊗ W(T₂)` at `T₁ ⊔ T₂` and
structure maps `ξ_a ⊗ id`, `id ⊗ ξ_b` along the edges. -/
theorem isPrintedBoxTensor_boxTensor [DecidableEq I₁] [DecidableEq I₂] (V : CommCube I₁ S)
    (W : CommCube I₂ S) : IsPrintedBoxTensor V W (boxTensor V W) :=
  ⟨boxTensor_obj_disjSum V W, boxTensor_structureMap_inl V W, boxTensor_structureMap_inr V W⟩

end CategoryTheory.CommCube
