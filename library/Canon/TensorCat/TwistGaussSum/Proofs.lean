import Canon.TensorCat.TwistGaussSum.Statements
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.ModularGaussSum
import Canon.Lemmas.TensorCat.TwistFiniteOrder

/-!
# Twists and Gauss sums of pre-modular categories: proof

Proof of the statement of `Canon.TensorCat.TwistGaussSum.Statements`.  Each of the four parts is
a lemma of `Canon.Lemmas.TensorCat`: the Gauss sums of a Deligne product
(`TensorCat.gaussSum_eq_mul_of_isDeligneProduct`), Vafa's theorem
(`TensorCat.IsPremodular.isOfFinOrder_twistScalar`), the cyclotomicity of the dimensions of the
simple objects and hence of the Gauss sums (`TensorCat.IsPremodular.gaussSum_mem_maxCyclotomic`),
the action of the complex conjugation on the Gauss sums
(`TensorCat.IsPremodular.cyclotomicConj_gaussSum`), and the two relations of the Gauss sums of a
modular category with its global dimension and with each other
(`TensorCat.IsModular.globalDim_eq_gaussSum_mul_gaussSum`,
`TensorCat.IsModular.isOfFinOrder_gaussSum_div_gaussSum`).
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Basic properties of twists and Gauss sums of a pre-modular category over an algebraically closed
field of characteristic zero.

Route: the source gives no proof of Proposition 6.7 and refers to Section 3.1 of Bakalov and
Kirillov. Part (i) is `TensorCat.gaussSum_eq_mul_of_isDeligneProduct`, whose hypothesis on the twist
of the product is `TensorCat.IsProdTwist` unfolded: the Deligne product is again a pre-modular
category (`TensorCat.isPremodular_of_isDeligneProduct`), and its simple objects are the images
`T (X, Y)` of pairs of simple objects, with twist and dimension the products
(`TensorCat.twistScalar_map_prod`, `TensorCat.ribbonScalarDim_map_prod`). Part (ii): the twists have
finite order by the theorem of Anderson, Moore and Vafa
`TensorCat.IsPremodular.isOfFinOrder_twistScalar` (from their equations `TensorCat.amv_equation`),
and the Gauss sums are cyclotomic by `TensorCat.IsPremodular.gaussSum_mem_maxCyclotomic`. Part
(iii): `TensorCat.IsModular.globalDim_eq_gaussSum_mul_gaussSum`, from the relation of EGNO
Proposition 8.15.4, and `TensorCat.IsPremodular.cyclotomicConj_gaussSum`: the complex conjugation
inverts the roots of unity (`cyclotomicConj.apply_eq_inv`) and fixes the dimensions
(`TensorCat.IsPremodular.cyclotomicConj_ribbonScalarDim`). Part (iv) is
`TensorCat.IsModular.isOfFinOrder_gaussSum_div_gaussSum`, from the determinants of the relations of
the modular group and part (ii). Departures: the source takes from the literature that the
dimensions of the simple objects lie in the cyclotomic field; here
`TensorCat.IsPremodular.ribbonScalarDim_mem_maxCyclotomic` proves it by viewing a simple object as a
simple object of the Drinfeld centre (`TensorCat.scalarDim_mem_maxCyclotomic`), a modular category,
whose S-matrix is cyclotomic by the Galois argument of Ng and Schauenburg on the projective
representation of the modular group (`TensorCat.IsModular.sMatrix_mem_adjoin`,
`ModularData.mem_of_trace_families`); and the conjugation of the Gauss sums is proved for every
pre-modular category, not only for modular ones. -/
theorem twist_gaussSum_properties_proved
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C]
    {C' : Type u₂} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    [BraidedCategory C'] [RightRigidCategory C']
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] [RightRigidCategory E]
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 C' ≅ 𝟭 C') (θE : 𝟭 E ≅ 𝟭 E) (T : C × C' ⥤ E) [T.Monoidal]
    (hθ : IsPremodular k θ) :
    (IsPremodular k θ' → IsDeligneProduct k T → IsProdBraided T →
      IsProdTwist T θ θ' θE →
      IsPremodular k θE ∧
        gaussSum k θE 1 = gaussSum k θ 1 * gaussSum k θ' 1 ∧
        gaussSum k θE (-1) = gaussSum k θ (-1) * gaussSum k θ' (-1)) ∧
    ((∀ X : SimpleClass C, IsOfFinOrder (twistScalar k θ X.out)) ∧
      gaussSum k θ 1 ∈ maxCyclotomic k ∧ gaussSum k θ (-1) ∈ maxCyclotomic k) ∧
    (IsModular k θ →
      globalDim k C = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      (∃ z : maxCyclotomic k,
        (z : k) = gaussSum k θ 1 ∧ (cyclotomicConj k z : k) = gaussSum k θ (-1)) ∧
      IsOfFinOrder (gaussSum k θ 1 / gaussSum k θ (-1))) := by
  refine ⟨fun hθ' hT hB hθE => ?_, ⟨fun X => hθ.isOfFinOrder_twistScalar k X,
    hθ.gaussSum_mem_maxCyclotomic k 1, hθ.gaussSum_mem_maxCyclotomic k (-1)⟩, fun h => ?_⟩
  · have hE := isPremodular_of_isDeligneProduct hθ hθ' hT hB hθE
    exact ⟨hE, gaussSum_eq_mul_of_isDeligneProduct hθ hθ' hE hT hB hθE 1,
      gaussSum_eq_mul_of_isDeligneProduct hθ hθ' hE hT hB hθE (-1)⟩
  · exact ⟨h.globalDim_eq_gaussSum_mul_gaussSum k,
      ⟨⟨gaussSum k θ 1, hθ.gaussSum_mem_maxCyclotomic k 1⟩, rfl,
        hθ.cyclotomicConj_gaussSum k 1 rfl⟩,
      h.isOfFinOrder_gaussSum_div_gaussSum k⟩

end TensorCat
