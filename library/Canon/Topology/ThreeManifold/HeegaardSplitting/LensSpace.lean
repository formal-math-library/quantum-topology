import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

noncomputable section

open scoped MatrixGroups

namespace GenusOneHeegaard

/-- The linear map of the torus `T² = (ℝ/ℤ)²` of an integer matrix `M`,
`(x, y) ↦ (M₀₀ x + M₀₁ y, M₁₀ x + M₁₁ y)`: it sends the cycle `b` (the second circle) to
`M₀₁ a + M₁₁ b`. For `M ∈ SL(2, ℤ)` it is the mapping class `M` of the torus.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def torusMap (M : Matrix (Fin 2) (Fin 2) ℤ) :
    C(UnitAddCircle × UnitAddCircle, UnitAddCircle × UnitAddCircle) where
  toFun x := (M 0 0 • x.1 + M 0 1 • x.2, M 1 0 • x.1 + M 1 1 • x.2)
  continuous_toFun := by fun_prop

/-- The linear maps of the torus compose as their matrices multiply.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusMap_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (x : UnitAddCircle × UnitAddCircle) :
    torusMap (M * N) x = torusMap M (torusMap N x) := by
  simp only [torusMap, ContinuousMap.coe_mk, Matrix.mul_apply, Fin.sum_univ_two, add_smul,
    mul_smul, smul_add]
  ext <;> simp only <;> abel

/-- The identity matrix acts on the torus as the identity.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
theorem torusMap_one (x : UnitAddCircle × UnitAddCircle) : torusMap 1 x = x := by
  simp [torusMap]

/-- The mapping class `Γ ∈ SL(2, ℤ)` of the torus as a homeomorphism of `T² = (ℝ/ℤ)²`, the linear
map `torusMap Γ`, with inverse `torusMap Γ⁻¹`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def torusHomeo (Γ : SL(2, ℤ)) : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun := torusMap Γ
  invFun := torusMap (Γ⁻¹ : SL(2, ℤ))
  left_inv x := by
    rw [← torusMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, torusMap_one]
  right_inv x := by
    rw [← torusMap_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, torusMap_one]
  continuous_toFun := (torusMap Γ).continuous
  continuous_invFun := (torusMap (Γ⁻¹ : SL(2, ℤ))).continuous

/-- The solid torus `D² × S¹`: the closed unit disc of `ℂ` times the circle `ℝ/ℤ`, whose factor
is the core.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
abbrev SolidTorus : Type := Metric.closedBall (0 : ℂ) 1 × UnitAddCircle

/-- The boundary torus of the solid torus, `(x, y) ↦ (e^{2πiy}, x)`: the cycle `b` goes to the
meridian `∂D² × {0}`, which bounds a disc, and the cycle `a` to the longitude `{1} × S¹`, parallel
to the core.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def boundaryInclusion : C(UnitAddCircle × UnitAddCircle, SolidTorus) where
  toFun x := (⟨(x.2.toCircle : ℂ), by
    simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩, x.1)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_fst
    exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)

/-- The gluing relation of the genus-one Heegaard gluing by `Γ`: the boundary point `ι(x)` of the
first solid torus is identified with the boundary point `ι(Γ x)` of the second.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def GlueRel (Γ : SL(2, ℤ)) (u v : SolidTorus ⊕ SolidTorus) : Prop :=
  ∃ x : UnitAddCircle × UnitAddCircle,
    u = .inl (boundaryInclusion x) ∧ v = .inr (boundaryInclusion (torusHomeo Γ x))

/-- The genus-one Heegaard gluing by the mapping class `Γ ∈ SL(2, ℤ)`: two solid tori `D² × S¹`
whose boundary tori are identified by `Γ` (`GlueRel`), with the quotient topology.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def HeegaardGluing (Γ : SL(2, ℤ)) : Type := Quot (GlueRel Γ)

/-- The quotient topology of the disjoint union of the two solid tori.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
instance topologicalSpace (Γ : SL(2, ℤ)) : TopologicalSpace (HeegaardGluing Γ) :=
  inferInstanceAs (TopologicalSpace (Quot (GlueRel Γ)))

/-- `Γ` maps the homology cycle `b` to `a^p b^q`: in `H₁(T²) = ℤ a ⊕ ℤ b = ℤ²`, `Γ (0, 1) = (p, q)`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
def SendsBTo (Γ : SL(2, ℤ)) (p q : ℤ) : Prop :=
  (Γ : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![0, 1] = ![p, q]

/-- The lens space `L_{p,q}`: the genus-one Heegaard gluing by a mapping class `Γ ∈ SL(2, ℤ)` of
the torus that maps the meridian cycle `b` to `a^p b^q`, so the meridian of the first solid torus is
glued to the curve running `p` times along and `q` times around the second. The mapping class is
an argument; up to homeomorphism the space does not depend on it, since two such classes differ by
a twist along the meridian disc. There is such a `Γ` only for coprime `p`, `q`.
See more: Dijkgraaf, Witten, Topological gauge theories and group cohomology, §6.6, pdf p. 53.
Catalogue: qt-def-lens-space-l-p-q. -/
abbrev LensSpace (p q : ℤ) (Γ : SL(2, ℤ)) (_ : SendsBTo Γ p q) : Type := HeegaardGluing Γ

end GenusOneHeegaard
