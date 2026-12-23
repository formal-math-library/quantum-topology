/-
Tests for the maps of derived tensor functors that maps of bimodules give.
-/
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Published5.PDGDerivedTensor.Sanity
import Canon.Published5.PDGDerivedTensorMap

/-!
# Tests for maps of derived tensor functors

The natural map `μ^L` is the one that is compatible with `μ ⊗_B -`.  It respects identities and
composites, and on the module `B` it is `μ`.  The zero map of an acyclic bimodule gives an
isomorphism, that of the ground field does not.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

namespace DerivedTensorMapSanity

open TensorSanity DerivedTensorSanity

universe u

section Left

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The left module under a module with a right action is the module. -/
def leftIso (V : Mod A) (ρ : (opposite B).carrier →ₐ[k] Module.End k V.carrier) (hcomm) (hdeg)
    (hd) : left (ofRightAction V ρ hcomm hdeg hd) ≅ V where
  hom :=
    { toLinearMap :=
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun a v => congrArg (a • ·) (congrArg (fun f => f v) (map_one ρ)) }
      map_mem := fun _ _ h => h
      map_d := fun _ => rfl }
  inv :=
    { toLinearMap :=
        { toFun := fun v => v
          map_add' := fun _ _ => rfl
          map_smul' := fun a v => (congrArg (a • ·) (congrArg (fun f => f v) (map_one ρ))).symm }
      map_mem := fun _ _ h => h
      map_d := fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A left module as a bimodule, on which the ground ring acts from the right. -/
def ofLeft (V : Mod A) : Bimodule A (Ground.alg k p δ) :=
  ofRightAction V ((Algebra.ofId k (Module.End k V.carrier)).comp
      (AlgEquiv.toOpposite k k).symm.toAlgHom)
    (fun a (b : kᵐᵒᵖ) v => smul_comm a b.unop v)
    (fun i j b hb v hv => by
      obtain ⟨(c : k), hc, rfl⟩ := hb
      change c ∈ (if i = 0 then (⊤ : Submodule k k) else ⊥) at hc
      change c • v ∈ _
      rcases eq_or_ne i 0 with rfl | hi
      · rw [zero_add]
        exact Submodule.smul_mem _ c hv
      · rw [if_neg hi, Submodule.mem_bot] at hc
        rw [hc, zero_smul]
        exact zero_mem _)
    fun (b : kᵐᵒᵖ) v => (V.d.map_smul b.unop v).trans
      ((zero_add _).symm.trans (congrArg (· + b.unop • V.d v) (zero_smul k v).symm))

end Left

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {X Y Z : Bimodule A B}

/-- Law. The map `μ^L` is the only natural map that is compatible with `μ ⊗_B -`. -/
theorem eq_derivedTensorMap_iff (μ : X ⟶ Y) (β : derivedTensor X ⟶ derivedTensor Y) :
    β = derivedTensorMap μ ↔
      ∀ N : Mod B, β.app (toDerived N) ≫ (derivedTensorCounit Y).app ((toHomotopy B).obj N) =
        (derivedTensorCounit X).app ((toHomotopy B).obj N) ≫
          toDerivedMap ((tensorFunctor.map μ).app N) := by
  refine ⟨fun h N => h ▸ derivedTensorMap_app μ ((toHomotopy B).obj N), fun h => ?_⟩
  exact Functor.leftDerived_ext (derivedTensor Y) (derivedTensorCounit Y) (quasiIso B)
    (derivedTensor X) _ _ (NatTrans.ext (funext fun N =>
      (h N.as).trans (derivedTensorMap_app μ N).symm))

/-- Law. The identity gives the identity. -/
theorem derivedTensorMap_id : derivedTensorMap (𝟙 X) = 𝟙 _ := by
  refine ((eq_derivedTensorMap_iff (𝟙 X) _).2 fun N => ?_).symm
  have h₁ : toDerivedMap ((tensorFunctor.map (𝟙 X)).app N) = 𝟙 (toDerived (tensor X N)) := by
    rw [tensorFunctor.map_id]
    exact ((derivedQ A).congr_map ((toHomotopy A).map_id _)).trans ((derivedQ A).map_id _)
  rw [h₁]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Law. Composites give composites. -/
theorem derivedTensorMap_comp (μ : X ⟶ Y) (ν : Y ⟶ Z) :
    derivedTensorMap (μ ≫ ν) = derivedTensorMap μ ≫ derivedTensorMap ν := by
  refine ((eq_derivedTensorMap_iff (μ ≫ ν) _).2 fun N => ?_).symm
  have h₁ : toDerivedMap ((tensorFunctor.map (μ ≫ ν)).app N) =
      toDerivedMap ((tensorFunctor.map μ).app N) ≫ toDerivedMap ((tensorFunctor.map ν).app N) := by
    rw [tensorFunctor.map_comp]
    exact ((derivedQ A).congr_map ((toHomotopy A).map_comp _ _)).trans ((derivedQ A).map_comp _ _)
  have h₂ := derivedTensorMap_app μ ((toHomotopy B).obj N)
  have h₃ := derivedTensorMap_app ν ((toHomotopy B).obj N)
  rw [h₁]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))

/-- Value. On the module `B` the natural map is `μ`. -/
theorem derivedTensorMap_regular (μ : X ⟶ Y) :
    (derivedTensorMap μ).app (toDerived (Mod.regular B)) ≫ (regularValue Y).hom =
      (regularValue X).hom ≫ toDerivedMap (leftMap μ) := by
  have h₁ : toDerivedMap ((tensorFunctor.map μ).app (Mod.regular B)) ≫
      toDerivedMap (tensorRegularIso Y).hom =
        toDerivedMap (tensorRegularIso X).hom ≫ toDerivedMap (leftMap μ) :=
    ((toHomotopy A ⋙ derivedQ A).map_comp _ _).symm.trans
      (((toHomotopy A ⋙ derivedQ A).congr_map (tensorRegularIso_naturality μ)).trans
        ((toHomotopy A ⋙ derivedQ A).map_comp _ _))
  have h₂ := derivedTensorMap_app μ ((toHomotopy B).obj (Mod.regular B))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)))

/-- Law. The isomorphism that a quasi-isomorphism gives is its map `μ^L`. -/
theorem derivedTensorMapIso_hom {μ : X ⟶ Y} (hμ : IsQuasiIso μ) :
    (derivedTensorMapIso μ hμ).1.hom = derivedTensorMap μ :=
  (derivedTensorMapIso μ hμ).2

/-- Value. The identity gives the identity. -/
theorem derivedTensorMapIso_refl : (derivedTensorMapIso (𝟙 X) (isQuasiIso_id X)).1 = Iso.refl _ :=
  Iso.ext ((derivedTensorMapIso_hom _).trans derivedTensorMap_id)

end Field

open InductionSanity in
/-- Example. A quasi-isomorphism need not be an isomorphism: the zero map of the free module over
`𝔽₃[x]` twisted by `x` gives an isomorphism of derived tensor functors. -/
theorem isIso_derivedTensorMap_zero :
    IsIso (derivedTensorMap (0 : ofLeft twistedFree ⟶ ofLeft twistedFree)) :=
  (isIso_derivedTensorMap_iff _).2 isQuasiIso_zero_twistedFree

open ModuleSanity (threeAlg) in
/-- Non-example. The zero map of the ground field gives none. -/
theorem not_isIso_derivedTensorMap_zero :
    ¬ IsIso (derivedTensorMap (0 : regularBimodule threeAlg ⟶ regularBimodule threeAlg)) :=
  fun h => by
  obtain ⟨g, -, -, ⟨a, -, h⟩, -⟩ := (isIso_derivedTensorMap_iff _).1 h
  let u : (regularBimodule threeAlg).carrier := (1 : ZMod 3)
  have hd : (regularBimodule threeAlg).d = 0 := rfl
  have h₁ : g 0 - u = 0 := (h u).trans <| Finset.sum_eq_zero fun i _ => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hd, zero_pow (n := 3 - 1 - 0) (by decide), LinearMap.zero_apply, map_zero, map_zero]
    · rw [hd, zero_pow hi, LinearMap.zero_apply]
  rw [map_zero, zero_sub, neg_eq_zero] at h₁
  exact one_ne_zero (α := ZMod 3) h₁

end DerivedTensorMapSanity

end Published5.PDG

end
