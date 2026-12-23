/-
The associativity of the tensor product of p-DG modules.
-/
import Canon.Published3.PDG.TensorFunctor

/-!
# Associativity of the tensor product of p-DG modules

## Main definitions

* `Published3.PDG.tensorAssoc M W`: the natural isomorphism `(M ⊗ W) ⊗ V ≅ M ⊗ (W ⊗ V)`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The isomorphism `(M ⊗ W) ⊗ V ≅ M ⊗ (W ⊗ V)` that moves the brackets. -/
def tensorAssocIso (M : PDG.Mod A) (W V : PDG.Mod B) :
    tensor (tensor M W) V ≅ tensor M (tensor W V) :=
  let e : (M.carrier ⊗[k] W.carrier) ⊗[k] V.carrier ≃ₗ[A.carrier]
      M.carrier ⊗[k] (W.carrier ⊗[k] V.carrier) :=
    AlgebraTensorModule.assoc k k A.carrier M.carrier W.carrier V.carrier
  have he : ∀ x, e ((tensor (tensor M W) V).d x) = (tensor M (tensor W V)).d (e x) :=
    LinearMap.congr_fun <|
      show e.toLinearMap.restrictScalars k ∘ₗ (tensor (tensor M W) V).d =
          (tensor M (tensor W V)).d ∘ₗ e.toLinearMap.restrictScalars k from
        TensorProduct.ext_threefold fun m w v => by
          show e ((M.d m ⊗ₜ[k] w + m ⊗ₜ[k] W.d w) ⊗ₜ[k] v + (m ⊗ₜ[k] w) ⊗ₜ[k] V.d v) =
            M.d m ⊗ₜ[k] (w ⊗ₜ[k] v) + m ⊗ₜ[k] (W.d w ⊗ₜ[k] v + w ⊗ₜ[k] V.d v)
          simp only [add_tmul, map_add, tmul_add, e, AlgebraTensorModule.assoc_tmul, add_assoc]
  { hom :=
      { toLinearMap := e.toLinearMap
        map_mem := fun _ _ hx => Submodule.assoc_mem_tensorGrading hx
        map_d := he }
    inv :=
      { toLinearMap := e.symm.toLinearMap
        map_mem := fun _ _ hx => Submodule.assoc_symm_mem_tensorGrading hx
        map_d := fun x => e.symm_apply_eq.2 <|
          ((he (e.symm x)).trans (congrArg (tensor M (tensor W V)).d (e.apply_symm_apply x))).symm }
    hom_inv_id := PDG.Mod.Hom.ext e.symm_comp
    inv_hom_id := PDG.Mod.Hom.ext e.comp_symm }

/-- The **associativity** of the tensor product of a p-DG module `M` with two p-complexes `W` and
`V`, the isomorphism `(M ⊗ W) ⊗ V ≅ M ⊗ (W ⊗ V)` that moves the brackets.  It is natural in `V`:
tensoring with `M ⊗ W` is tensoring with `W` and then with `M`.

Convention: `W` and `V` are the p-complexes that underlie p-DG modules over any p-DG algebra `B`, and they stand on the right of `M`, as for `Published3.PDG.tensor`.

See more: standard notion (associativity of the tensor product over a commutative ring) -/
def tensorAssoc (M : PDG.Mod A) (W : PDG.Mod B) :
    tensorFunctor.obj (tensor M W) ≅ (tensorFunctor (B := B)).obj W ⋙ tensorFunctor.obj M :=
  NatIso.ofComponents (tensorAssocIso M W) fun {V V'} g =>
    let φ := (tensorFunctor.obj (tensor M W)).map g ≫ (tensorAssocIso M W V').hom
    let ψ := (tensorAssocIso M W V).hom ≫ (tensorFunctor.obj M).map ((tensorFunctor.obj W).map g)
    have h : φ.toLinearMap.restrictScalars k = ψ.toLinearMap.restrictScalars k :=
      TensorProduct.ext_threefold fun _ _ _ => rfl
    PDG.Mod.Hom.ext (LinearMap.ext fun x => (LinearMap.congr_fun h x :))

end Published3.PDG
