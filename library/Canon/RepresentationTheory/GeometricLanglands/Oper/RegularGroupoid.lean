import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Canon.RepresentationTheory.GeometricLanglands.Oper.Coordinate
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.RepresentationTheory.Induced
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

noncomputable section

universe u v w

open scoped PowerSeries TensorProduct

namespace PowerSeries

/-- `Aut O`: the group of continuous automorphisms of `O = k⟦t⟧` (`t`-adic topology), i.e. of the
disc `D = Spec O`, with `(φ ∘ ψ)(t) = φ(ψ(t))`; `φ` is determined by `φ(t) = a₁ t + a₂ t² + ⋯`.
See more: frenkel-langlands-loop-groups, §3.5.3, pp. 90-91, prose.
Catalogue: rt-def-group-automorphisms-formal-disc. -/
def autDisc (k : Type u) [Field k] : Subgroup (k⟦X⟧ ≃ₐ[k] k⟦X⟧) :=
  letI : WithIdeal k⟦X⟧ := ⟨Ideal.span {X}⟩
  { carrier := {φ | Continuous φ ∧ Continuous φ.symm}
    mul_mem' := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ⟨h₁.comp h₃, h₄.comp h₂⟩
    one_mem' := ⟨continuous_id, continuous_id⟩
    inv_mem' := fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩ }

/-- Membership in `Aut O`: `φ` and `φ⁻¹` are continuous for the `t`-adic topology.
See more: frenkel-langlands-loop-groups, §3.5.3, pp. 90-91, prose.
Catalogue: rt-def-group-automorphisms-formal-disc. -/
@[simp] theorem mem_autDisc {k : Type u} [Field k] {φ : k⟦X⟧ ≃ₐ[k] k⟦X⟧} :
    φ ∈ autDisc k ↔
      letI : WithIdeal k⟦X⟧ := ⟨Ideal.span {X}⟩; Continuous φ ∧ Continuous φ.symm :=
  Iff.rfl

end PowerSeries

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- An isomorphism `(F_G, ∇) ≅ (F'_G, ∇')` of the `PGL₂`-bundles with connection underlying the
opers `∂ + M`, `∂ + M'`: an automorphism `σ ∈ Aut_A(M₂(A)) = PGL₂(A)` of the trivial bundle
intertwining `Y ↦ ∂Y + [M, Y]` and `Y ↦ ∂Y + [M', Y]`; `σ` need not preserve the `B`-reduction.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-groupoid-isom-reg-op-g-regular-opers-disc. -/
@[ext]
structure SlTwoOperForm.ConnIso (c : CurveCoordinate k A) (F F' : SlTwoOperForm A) where
  /-- The gauge transformation, as an automorphism of the matrix algebra bundle. -/
  toAlgEquiv : Matrix (Fin 2) (Fin 2) A ≃ₐ[A] Matrix (Fin 2) (Fin 2) A
  map_conn (Y : Matrix (Fin 2) (Fin 2) A) :
    toAlgEquiv (Y.map c.deriv + (F.form * Y - Y * F.form)) =
      (toAlgEquiv Y).map c.deriv + (F'.form * toAlgEquiv Y - toAlgEquiv Y * F'.form)

/-- `Isom^reg_{Op_𝔤}` on `R`-points, `G = PGL₂`: objects are regular opers on `D_R` (forms
`∂ₜ + M`, `M ∈ 𝔰𝔩₂(R⟦t⟧)`), morphisms `χ ⟶ χ'` the isomorphisms `(F_G, ∇) ≃ (F'_G, ∇')`.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-groupoid-isom-reg-op-g-regular-opers-disc. -/
def IsomRegOpers (R : Type u) [CommRing R] : Type u := SlTwoOperForm R⟦X⟧

/-- The object of `Isom^reg_{Op_𝔤}` given by a regular oper form `∂ₜ + M` on `D_R`; the inverse
`IsomRegOpers.of.symm` reads off the form of an object.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-groupoid-isom-reg-op-g-regular-opers-disc. -/
def IsomRegOpers.of {R : Type u} [CommRing R] : SlTwoOperForm R⟦X⟧ ≃ IsomRegOpers R :=
  Equiv.refl _

/-- The structure map `Isom^reg_{Op_𝔤} → Op^reg` on objects (source and target of a morphism):
an object `∂ₜ + M` goes to its `B`-gauge class `χ ∈ Op^reg(R) = RegOpers R`.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-groupoid-isom-reg-op-g-regular-opers-disc. -/
def IsomRegOpers.toRegOpers {R : Type u} [CommRing R] (F : IsomRegOpers R) : RegOpers R :=
  Quotient.mk _ (IsomRegOpers.of.symm F)

/-- The groupoid structure of `Isom^reg_{Op_𝔤}`: composition and inverses of gauge isomorphisms.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.4, p. 40, unnumbered.
Catalogue: rt-def-groupoid-isom-reg-op-g-regular-opers-disc. -/
instance (R : Type u) [CommRing R] : CategoryTheory.Groupoid (IsomRegOpers R) where
  Hom F F' := SlTwoOperForm.ConnIso (discCoordinate R) F F'
  id _ := ⟨AlgEquiv.refl, fun _ => rfl⟩
  comp f g := ⟨f.toAlgEquiv.trans g.toAlgEquiv, fun Y => by
    simp only [AlgEquiv.trans_apply, f.map_conn, g.map_conn]⟩
  id_comp _ := SlTwoOperForm.ConnIso.ext (AlgEquiv.ext fun _ => rfl)
  comp_id _ := SlTwoOperForm.ConnIso.ext (AlgEquiv.ext fun _ => rfl)
  assoc _ _ _ := SlTwoOperForm.ConnIso.ext (AlgEquiv.ext fun _ => rfl)
  inv f := ⟨f.toAlgEquiv.symm, fun Y => f.toAlgEquiv.injective <| by
    rw [AlgEquiv.apply_symm_apply, f.map_conn, AlgEquiv.apply_symm_apply]⟩
  inv_comp f := SlTwoOperForm.ConnIso.ext (AlgEquiv.ext f.toAlgEquiv.apply_symm_apply)
  comp_inv f := SlTwoOperForm.ConnIso.ext (AlgEquiv.ext f.toAlgEquiv.symm_apply_apply)

end AlgebraicGeometry

namespace Rep

/-- `R_{Z_G} = π_! e` for `π : pt → pt/Z_G`, `e ∈ Vect = Shv_Betti(pt)`: for finite `Z_G`
(`Shv_Betti(pt/Z_G) = Rep(Z_G)`), the induction of the trivial `e`-line from the trivial group.
See more: glc-i-construction-functor, §3.3.3.
Catalogue: rt-def-r-z-g. -/
abbrev centerInd (k : Type u) [Field k] (G : Type u) [Group G] [Finite (Subgroup.center G)] :
    Rep.{u} k (Subgroup.center G) :=
  Rep.ind (1 : Unit →* Subgroup.center G) (Rep.trivial k Unit k)

end Rep

namespace CliffordAlgebra

variable (k : Type u) [Field k] (g : Type v) [AddCommGroup g] [Module k g]

/-- `Spin(𝔤) = Λ(𝔤*)` as a `Cliff(𝔤 ⊕ 𝔤*)`-module: `(φ, x)` acts by `φ ∧ - + ι_x`, squaring to
`φ x` (the form `QuadraticForm.dualProd`).
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
def spinAction : CliffordAlgebra (QuadraticForm.dualProd k g) →ₐ[k]
    Module.End k (ExteriorAlgebra k (Module.Dual k g)) :=
  CliffordAlgebra.lift _ ⟨LinearMap.mul k _ ∘ₗ ExteriorAlgebra.ι k ∘ₗ LinearMap.fst k _ _ +
      contractLeft ∘ₗ Module.Dual.eval k g ∘ₗ LinearMap.snd k _ _,
    fun p => LinearMap.ext fun ω => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mul_apply', contractLeft_ι_mul,
      contractLeft_contractLeft, Module.Dual.eval_apply, QuadraticForm.dualProd_apply,
      Module.algebraMap_end_apply, mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
      zero_add, add_zero]
    abel⟩

/-- `M_DR = M ⊗ Spin(𝔤) = M ⊗ Λ(𝔤*)`, the de Rham forms of `M`.
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
abbrev DeRhamModule (M : Type w) [AddCommGroup M] [Module k M] : Type _ :=
  M ⊗[k] ExteriorAlgebra k (Module.Dual k g)

variable (M : Type w) [AddCommGroup M] [Module k M]

/-- `i_r`: the action of `Λ(𝔤) ⊂ Cliff(𝔤, 𝔤*)` on `M_DR` (contraction, `x ↦ (0, x)`).
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
def deRhamContraction : ExteriorAlgebra k g →ₐ[k] Module.End k (DeRhamModule k g M) :=
  (Module.End.lTensorAlgHom k _ M).comp ((spinAction k g).comp (CliffordAlgebra.map
    { toLinearMap := LinearMap.inr k _ _, map_app' := fun x => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_inr,
          QuadraticForm.dualProd_apply, LinearMap.zero_apply, zero_apply] }))

/-- `i_r*`: the action of `Λ(𝔤*) ⊂ Cliff(𝔤, 𝔤*)` on `M_DR` (wedge, `φ ↦ (φ, 0)`).
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
def deRhamWedge : ExteriorAlgebra k (Module.Dual k g) →ₐ[k] Module.End k (DeRhamModule k g M) :=
  (Module.End.lTensorAlgHom k _ M).comp ((spinAction k g).comp (CliffordAlgebra.map
    { toLinearMap := LinearMap.inl k _ _, map_app' := fun φ => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_inl,
          QuadraticForm.dualProd_apply, map_zero, zero_apply] }))

variable (O : Type*) [CommRing O] [Algebra k O] [Module O M] [IsScalarTower k O M]

/-- `i`: the `O_G`-linear extension of `i_r` to `T(G) = O_G ⊗ 𝔤`, `i(f ⊗ x) = f · i_r(x)`, for
`M` the `O_G`-module underlying an object of `D(G)-mod`.
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
def vectorFieldAction : O ⊗[k] g →ₗ[k] Module.End k (DeRhamModule k g M) :=
  TensorProduct.lift <| (LinearMap.mul k _).compl₁₂
    ((Module.End.rTensorAlgHom k M _).comp (Algebra.lsmul k k M)).toLinearMap
    ((deRhamContraction k g M).toLinearMap ∘ₗ ExteriorAlgebra.ι k)

/-- `i*`: the `O_G`-linear extension of `i_r*` to `T*(G) = O_G ⊗ 𝔤*`, `i*(f ⊗ φ) = f · i_r*(φ)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §21.3, unnumbered.
Catalogue: rt-def-clifford-module-m-dr-m-spin. -/
def formAction : O ⊗[k] Module.Dual k g →ₗ[k] Module.End k (DeRhamModule k g M) :=
  TensorProduct.lift <| (LinearMap.mul k _).compl₁₂
    ((Module.End.rTensorAlgHom k M _).comp (Algebra.lsmul k k M)).toLinearMap
    ((deRhamWedge k g M).toLinearMap ∘ₗ ExteriorAlgebra.ι k)

end CliffordAlgebra
