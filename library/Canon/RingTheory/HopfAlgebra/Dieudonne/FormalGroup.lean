import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.ComplementaryLemmas.Dieudonne.RingModule

noncomputable section

universe u

open CategoryTheory Limits TensorProduct WithConv

namespace FiniteCommGroupScheme

variable {k : Type u} [Field k]

/-- The Cartier dual `D(N)` of `N`, represented by the dual Hopf algebra `A(N)*`: the linear forms
on `A(N)`, with the transposes of the structure maps of `A(N)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-cartier-duality-2. -/
def cartierDual (N : FiniteCommGroupScheme k) : N.CartierDual where
  dual :=
    { carrier := Hopf.Dual k N.carrier
      commRing :=
        { (inferInstance : Ring (Hopf.Dual k N.carrier)) with
          mul_comm := fun f g => mul_comm (G := WithConv (N.carrier →ₗ[k] k)) f g }
      hopfAlgebra := Hopf.Dual.instHopfAlgebra k N.carrier
      isCocomm := ⟨LinearMap.ext fun f => Hopf.Dual.tensor_ext fun x y => by
        change Hopf.Dual.dualDistrib k _ (TensorProduct.comm k _ _ (Hopf.Dual.comul k _ f)) _ =
          Hopf.Dual.dualDistrib k _ (Hopf.Dual.comul k _ f) _
        rw [Hopf.Dual.dualDistrib_comm_tmul, Hopf.Dual.dualDistrib_comul_tmul,
          Hopf.Dual.dualDistrib_comul_tmul, mul_comm]⟩ }
  pairing := Hopf.Dual.linearEquiv k N.carrier
  pairing_mul _ _ := rfl
  pairing_one := rfl
  dualDistrib_comul f := by
    ext x y
    exact Hopf.Dual.dualDistrib_comul_tmul k N.carrier f x y
  counit_eq _ := rfl
  pairing_antipode _ := rfl

/-- Cartier duality `D : N_k → N_k`, a contravariant functor.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-cartier-duality-2. -/
def cartierDuality : (FiniteCommGroupScheme k)ᵒᵖ ⥤ FiniteCommGroupScheme k where
  obj N := N.unop.cartierDual.dual
  map {N M} f := CartierDual.map f.unop M.unop.cartierDual N.unop.cartierDual
  map_id _ := rfl
  map_comp _ _ := rfl

end FiniteCommGroupScheme

namespace DieudonneRing

section Transpose

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {M M' : Type u} [AddCommGroup M] [Module (DieudonneRing p k) M] [AddCommGroup M']
  [Module (DieudonneRing p k) M'] (f : M →ₗ[DieudonneRing p k] M')

/-- `χ ↦ χ ∘ f` as a map of abelian groups `Mod_A(M', K/A) → Mod_A(M, K/A)`.
See more: hazewinkel-formal-groups, (E.4.1)(c), unnumbered, p. 424.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
def transpose : dualCarrier p k M' →+ dualCarrier p k M where
  toFun χ := ⟨χ.1.comp f.toAddMonoidHom, fun c m =>
    (congrArg χ.1 (map_smul f _ m)).trans (χ.2 c (f m))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The transpose `f* : M'* → M*`, `χ ↦ χ ∘ f`, of a map `f : M → M'` of `D_k`-modules.
See more: hazewinkel-formal-groups, (E.4.1)(c), unnumbered, p. 424.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
def dualMap : dualCarrier p k M' →ₗ[DieudonneRing p k] dualCarrier p k M :=
  mkLinearMap (transpose f)
    (fun c χ => Subtype.ext <| AddMonoidHom.ext fun m =>
      ((dualOf p k M').eval_smul_left c χ (f m)).trans
        ((dualOf p k M).eval_smul_left c (transpose f χ) m).symm)
    (fun χ => Subtype.ext <| AddMonoidHom.ext fun m =>
      ((dualOf p k M').eval_F χ (f m)).trans <|
        (congrArg (fun x => frobeniusQuot p k (χ.1 x)) (map_smul f _ m)).symm.trans
          ((dualOf p k M).eval_F (transpose f χ) m).symm)
    (fun χ => Subtype.ext <| AddMonoidHom.ext fun m =>
      Function.LeftInverse.injective (frobeniusQuotInv_frobeniusQuot p k) <|
        ((dualOf p k M').frobeniusQuot_eval_V χ (f m)).trans <|
          (congrArg χ.1 (map_smul f _ m)).symm.trans
            ((dualOf p k M).frobeniusQuot_eval_V (transpose f χ) m).symm)

end Transpose

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- Hazewinkel's duality `M ↦ M* = Mod_A(M, K/A)` as a contravariant functor on `D_k`-modules.
See more: hazewinkel-formal-groups, (E.4.1)(c), unnumbered, p. 424.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
def duality : (ModuleCat.{u} (DieudonneRing p k))ᵒᵖ ⥤ ModuleCat.{u} (DieudonneRing p k) where
  obj M := (dualOf p k M.unop).dual
  map f := ModuleCat.ofHom (dualMap f.unop.hom)
  map_id _ := rfl
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- The Dieudonné module `M(N) = colim_n Hom(N, W_n)` of a group scheme `N` in `N_ll` or `N_lu`
(étale or infinitesimal, with infinitesimal dual), contravariant in `N`: the homomorphisms from `N`
to the group schemes `W_n` of Witt vectors of length `n`, with `f` and `V` acting through the
Frobenius and the Verschiebung of `W_n` and `a ∈ W(k)` as the multiplication by `σ^{1-n}(a)`.
See more: hazewinkel-formal-groups, (E.4.1)(b), unnumbered, p. 423. -/
def unipotentModule : (FiniteCommGroupScheme k)ᵒᵖ ⥤ ModuleCat.{u} (DieudonneRing p k) where
  obj N := ModuleCat.of _ (HopfAlgebra.DieudonneModule p k N.unop.carrier)
  map f := ModuleCat.ofHom
    (ComplementaryLemmas.Dieudonne.mapLinear p (FiniteCommGroupScheme.bialgHom f.unop))
  map_id _ := congrArg ModuleCat.ofHom ComplementaryLemmas.Dieudonne.mapLinear_id
  map_comp _ _ := congrArg ModuleCat.ofHom (ComplementaryLemmas.Dieudonne.mapLinear_comp _ _)

/-- The Dieudonné module `M(N) = M(D(N))*` of an infinitesimal group scheme `N`, contravariant in
`N`: the dual of the module `colim_n Hom(D(N), W_n)` of its Cartier dual, which is unipotent.
Convention: an infinitesimal `N` is the product of a group with étale dual, for which the source
defines `M(N)` as `M(D(N))*`, and of one with infinitesimal dual, for which it defines `M(N)` as
`colim_n Hom(N, W_n)` and states `M(N) = M(D(N))*`. Here `M(D(N))*` is taken for both parts.
See more: hazewinkel-formal-groups, (E.4.1)(c), unnumbered, p. 424.
Catalogue: ht-con-duality-of-d-modules-and-the-dieudonn-module-m-n-for-n-in-n. -/
def infinitesimalModule : (FiniteCommGroupScheme k)ᵒᵖ ⥤ ModuleCat.{u} (DieudonneRing p k) :=
  FiniteCommGroupScheme.cartierDuality ⋙ (unipotentModule p k).rightOp ⋙ duality p k

/-- The Dieudonné module `M(G) = lim_ν M(N_ν)` of an `n`-dimensional commutative formal group law
`G` over a perfect field, for its infinitesimal subgroups `N_ν`, `X_i^{p^ν} = 0`.
See more: hazewinkel-formal-groups, (E.4.1)(d), unnumbered, p. 424.
Catalogue: ht-con-dieudonn-module-of-a-formal-group. -/
def formalGroupModule {n : ℕ} {G : MvFormalGroup k n} [G.IsComm]
    (T : MvFormalGroup.TruncationTower p k G) : ModuleCat.{u} (DieudonneRing p k) :=
  limit (T.obj.op ⋙ infinitesimalModule p k)

end DieudonneRing
