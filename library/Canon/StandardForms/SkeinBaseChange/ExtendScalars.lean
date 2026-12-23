import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.StandardForms.SkeinBaseChange.ExtendRep
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Extension of scalars of `Rep_q(G)`

Let `k → L` be a homomorphism from a commutative ring to a field and `q_L` the image of `q`.  An
object of `Rep_q(G)` over `k` becomes one over `L` by extension of scalars, and this is a
monoidal functor on the objects that are free of finite rank.

## Main definitions

* `StandardForms.SkeinBaseChange.extendObj L V`: the object `L ⊗ V`.
* `StandardForms.SkeinBaseChange.extendScalars L`: the monoidal functor `V ↦ L ⊗ V`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (L : Type u) [Field L] [Algebra k L]

/-- The object `L ⊗ V` over `L` of an object `V` of `Rep_q(G)` over `k`: the image `1 ⊗ u` of an
element of the integral form acts by the scalar extension of its action, and the piece of degree
`x` is spanned by the `1 ⊗ v` with `v` of degree `x`. -/
def extendObj (V : LusztigRep G k q) :
    LusztigRep G L (Units.map (algebraMap k L : k →* L) q) where
  V := L ⊗[k] V.V
  ρ := extendRep L V.ρ
  weight x := (V.weight x).baseChange L
  iSupIndep_weight := V.iSupIndep_fractionWeight L
  iSup_weight := V.iSup_fractionWeight L
  K_apply μ x t ht := by
    rw [extendRep_K, baseChange_apply_eq_smul L (V.K_apply μ x) ht, ← map_zpow]
    rfl
  kBinomial_apply i c n x t ht := by
    rw [extendRep_kBinomial, baseChange_apply_eq_smul L (V.kBinomial_apply i c n x) ht,
      map_qBinomialInt, map_pow]
  E_mem i r x t ht := by
    rw [extendRep_E]
    exact baseChange_apply_mem L (V.E_mem i r x) ht
  F_mem i r x t ht := by
    rw [extendRep_F]
    exact baseChange_apply_mem L (V.F_mem i r x) ht
  finite_E i t := by
    simp only [extendRep_E]
    exact finite_baseChange_apply L _ (V.finite_E i) t
  finite_F i t := by
    simp only [extendRep_F]
    exact finite_baseChange_apply L _ (V.finite_F i) t

/-- The morphism `L ⊗ V ⟶ L ⊗ W` of a morphism `V ⟶ W`. -/
def extendMap {V W : LusztigRep G k q} (f : V ⟶ W) : extendObj L V ⟶ extendObj L W :=
  ⟨f.1.baseChange L, baseChange_comp_extendRep L f.2.1, fun x _ hv =>
    baseChange_apply_mem L (f.2.2 x) hv⟩

/-- The unit comparison `L ≅ L ⊗ k` of extension of scalars. -/
def extendUnitIso : 𝟙_ (LusztigRep G L (Units.map (algebraMap k L : k →* L) q)) ≅
    extendObj L (𝟙_ (LusztigRep G k q)) :=
  LusztigRep.isoOfLinearEquiv
    (X := LusztigRep.trivial G L (Units.map (algebraMap k L : k →* L) q))
    (Y := extendObj L (LusztigRep.trivial G k q)) (AlgebraTensorModule.rid k L L).symm
    (isRepHom_rid_symm_extendRep L)
    (fun _ _ ht => rid_symm_mem_baseChange_singleDegree (k := k) L ht)
    (fun _ _ ht => rid_mem_singleDegree (k := k) L ht)

/-- The tensor comparison `(L ⊗ V) ⊗ (L ⊗ W) ≅ L ⊗ (V ⊗ W)` of extension of scalars. -/
def extendTensorIso (V W : LusztigRep G k q) :
    extendObj L V ⊗ extendObj L W ≅ extendObj L (V ⊗ W) :=
  LusztigRep.isoOfLinearEquiv (AlgebraTensorModule.distribBaseChange k L V.V W.V).symm
    (isRepHom_distribBaseChange_symm L G.isFiniteType V.ρ W.ρ)
    (fun _ _ ht => distribBaseChange_symm_mem L ht)
    (fun _ _ ht => distribBaseChange_mem L ht)

variable (G q) in
/-- **Extension of scalars** from `k` to `L` on the objects of `Rep_q(G)` that are free of finite
rank: the functor `V ↦ L ⊗ V` to the objects of finite dimension over `L` at the image of `q`.
An element `1 ⊗ u` of the quantum group over `L` acts on `L ⊗ V` by the scalar extension of the
action of `u`, the degrees are kept, and a morphism `f` goes to `1 ⊗ f`. -/
def extendScalars : FreeLusztigRep G k q ⥤
    FreeLusztigRep G L (Units.map (algebraMap k L : k →* L) q) where
  obj V := ⟨extendObj L V.obj, inferInstanceAs (Module.Finite L (L ⊗[k] V.obj.V)),
    inferInstanceAs (Module.Free L (L ⊗[k] V.obj.V))⟩
  map f := ObjectProperty.homMk (extendMap L f.hom)
  map_id _ := ObjectProperty.hom_ext _ (LusztigRep.hom_ext LinearMap.baseChange_id)
  map_comp f g := ObjectProperty.hom_ext _
    (LusztigRep.hom_ext (LinearMap.baseChange_comp f.hom.1 g.hom.1))

/-- Extension of scalars is monoidal, with the canonical comparisons of extension of scalars of
modules. -/
instance extendScalarsMonoidal : (extendScalars G q L).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (extendUnitIso L)
      μIso := fun V W => ObjectProperty.isoMk _ (extendTensorIso L V.obj W.obj)
      μIso_hom_natural_left := fun f W => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (distribBaseChange_symm_map_left (W := W.obj.V) L f.hom.1))
      μIso_hom_natural_right := fun V f => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (distribBaseChange_symm_map_right (V := V.obj.V) L f.hom.1))
      associativity := fun U V W => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (distribBaseChange_symm_assoc (k := k) (U := U.obj.V) (V := V.obj.V)
          (W := W.obj.V) L))
      left_unitality := fun V => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (lid_eq_distribBaseChange_symm (k := k) L V.obj.V))
      right_unitality := fun V => ObjectProperty.hom_ext _
        (LusztigRep.hom_ext (rid_eq_distribBaseChange_symm (k := k) L V.obj.V)) }

end StandardForms.SkeinBaseChange

end
