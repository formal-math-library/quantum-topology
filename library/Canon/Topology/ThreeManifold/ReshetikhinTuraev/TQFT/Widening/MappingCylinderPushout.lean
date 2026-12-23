import Canon.Topology.ThreeManifold.ReshetikhinTuraev.TQFT

open scoped Manifold ContDiff
open Set

universe u v

noncomputable section

namespace HQFT.XManifold.MappingCylinder

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
variable {M : XManifold.{u} X x n} {φ : M.XHomeomorph M} {W : XCobordism.{u} X x n}

/-- The gluing relation of the mapping cylinder `([0,1] × M) ∪_{(x,1)∼φ(x)} M` on the sum
`([0,1] × M) ⊕ M`: the point `(1, m)` of `[0,1] × M` is related to the point `φ(m)` of `M`.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
def GluingRel (φ : M.XHomeomorph M) :
    (Icc (0 : ℝ) 1 × M.M) ⊕ M.M → (Icc (0 : ℝ) 1 × M.M) ⊕ M.M → Prop :=
  fun a b => ∃ m, a = Sum.inl (⟨1, zero_le_one, le_rfl⟩, m) ∧ b = Sum.inr (φ.toDiffeomorph m)

/-- The map induced on the glued space `([0,1] × M) ∪_{(x,1)∼φ(x)} M` by
`(t, m) ↦ C.toDiffeomorph (m, t)` and `y ↦ W.incl₁ (C.base₁.toDiffeomorph y)`; the two agree on
glued points by the field `one`.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
def descend (C : M.MappingCylinder φ W) : Quot (GluingRel φ) → W.W :=
  Quot.lift
    (Sum.elim (fun p => C.toDiffeomorph (p.2, p.1)) fun y => W.incl₁ (C.base₁.toDiffeomorph y))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      exact C.one m)

/-- The induced map on the glued space is continuous.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
theorem continuous_descend (C : M.MappingCylinder φ W) : Continuous C.descend :=
  continuous_quot_lift _
    (Continuous.sumElim (C.toDiffeomorph.continuous.comp continuous_swap)
      (W.isClosedEmbedding₁.continuous.comp C.base₁.toDiffeomorph.continuous))

/-- The homeomorphism from the glued space `([0,1] × M) ∪_{(x,1)∼φ(x)} M` onto `W` induced by a
mapping cylinder; its inverse sends `w` to the class of `(t, m)` with
`C.toDiffeomorph (m, t) = w`.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
def pushoutHomeomorph (C : M.MappingCylinder φ W) : Quot (GluingRel φ) ≃ₜ W.W where
  toFun := C.descend
  invFun w := Quot.mk _ (Sum.inl (C.toDiffeomorph.symm w).swap)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk a =>
      rcases a with ⟨t, m⟩ | y
      · show Quot.mk _ (Sum.inl (C.toDiffeomorph.symm (C.toDiffeomorph (m, t))).swap) = _
        rw [Diffeomorph.symm_apply_apply]
        rfl
      · show Quot.mk _ (Sum.inl (C.toDiffeomorph.symm (W.incl₁ (C.base₁.toDiffeomorph y))).swap) =
          Quot.mk _ (Sum.inr y)
        have h : W.incl₁ (C.base₁.toDiffeomorph y) =
            C.toDiffeomorph (φ.toDiffeomorph.symm y, ⟨1, zero_le_one, le_rfl⟩) := by
          rw [C.one, Diffeomorph.apply_symm_apply]
        rw [h, Diffeomorph.symm_apply_apply]
        exact Quot.sound ⟨φ.toDiffeomorph.symm y, rfl, by rw [Diffeomorph.apply_symm_apply]⟩
  right_inv w := by
    show C.toDiffeomorph (C.toDiffeomorph.symm w) = w
    exact C.toDiffeomorph.apply_symm_apply w
  continuous_toFun := C.continuous_descend
  continuous_invFun :=
    continuous_quot_mk.comp
      (continuous_inl.comp (continuous_swap.comp C.toDiffeomorph.symm.continuous))

/-- On the class of `(t, m) ∈ [0,1] × M` the homeomorphism is `C.toDiffeomorph (m, t)`.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
theorem pushoutHomeomorph_inl (C : M.MappingCylinder φ W) (t : Icc (0 : ℝ) 1) (m : M.M) :
    C.pushoutHomeomorph (Quot.mk _ (Sum.inl (t, m))) = C.toDiffeomorph (m, t) :=
  rfl

/-- On the class of `y ∈ M` (the glued copy) the homeomorphism is
`W.incl₁ (C.base₁.toDiffeomorph y)`.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
theorem pushoutHomeomorph_inr (C : M.MappingCylinder φ W) (y : M.M) :
    C.pushoutHomeomorph (Quot.mk _ (Sum.inr y)) = W.incl₁ (C.base₁.toDiffeomorph y) :=
  rfl

/-- For `C : MappingCylinder φ W`,
`(t, m) ↦ C.toDiffeomorph (m, t)` and `y ↦ W.incl₁ (C.base₁.toDiffeomorph y)` descend to a
homeomorphism from `([0,1] × M) ∪_{(x,1)∼φ(x)} M` onto `W`. The glued space is written out as
the quotient of `([0,1] × M) ⊕ M` by `(1, m) ∼ φ(m)`; ⸤descend⸥ is the two equations on the
classes of the two summands.
See more: detcherry-kalfagianni-gromov-norm, §3.2, 'Mapping Cylinders', prose.
Catalogue: qt-con-mapping-cylinder-3. -/
theorem exists_homeomorph_pushout (C : M.MappingCylinder φ W) :
    ∃ e : Quot (fun a b : (Icc (0 : ℝ) 1 × M.M) ⊕ M.M =>
        ∃ m, a = Sum.inl (⟨1, zero_le_one, le_rfl⟩, m) ∧ b = Sum.inr (φ.toDiffeomorph m)) ≃ₜ W.W,
      (∀ t m, e (Quot.mk _ (Sum.inl (t, m))) = C.toDiffeomorph (m, t)) ∧
      ∀ y, e (Quot.mk _ (Sum.inr y)) = W.incl₁ (C.base₁.toDiffeomorph y) :=
  ⟨C.pushoutHomeomorph, fun _ _ => rfl, fun _ => rfl⟩

end HQFT.XManifold.MappingCylinder

end
