import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup

/-!
# The root datum of `sl₂` and semilinear (anti)automorphisms

The root datum and symmetriser that specialise Lusztig's constructions to `sl₂`, and the type of
additive bijections of an algebra over `k(q)` that preserve or reverse products and act on
scalars by `q ↦ q^ε`, used to state maps of modified quantum groups.  The antiautomorphisms
`σ`, `τ` and `ρ` of `U_q(sl₂)` are defined in modules of their own.

## Main definitions

* `QuantumGroup.sl2WeightDatum`, `QuantumGroup.sl2Symmetriser`: the datum of `sl₂`.
* `QuantumGroup.SemilinearBijection`: semilinear (anti)automorphisms.
-/


noncomputable section

open Matrix.RootDatum

namespace QuantumGroup

variable (k : Type*) [Field k]

/-- The root datum of `sl₂`: weight lattice `ℤ`, simple root `2`, coroot the identity form. -/
def sl2WeightDatum :
    (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ).RootDatum ℤ (Module.Dual ℤ ℤ) where
  isGeneralizedCartan := ⟨fun _ => rfl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ => Iff.rfl⟩
  free_X := inferInstance; finite_X := inferInstance; free_Y := inferInstance
  finite_Y := inferInstance; pairing := LinearMap.id; isPerfPair := inferInstance
  simpleRoot _ := 2; simpleCoroot _ := LinearMap.id
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot _ _ := rfl

abbrev sl2Symmetriser : (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ).Symmetriser :=
  ⟨1, fun _ => Nat.one_pos, fun _ _ => rfl⟩


@[simp] theorem sl2Symmetriser_apply (i : Unit) : sl2Symmetriser i = 1 := rfl

structure SemilinearBijection (A : Type*) [Ring A] [Algebra (RatFunc k) A] (anti : Bool) (ε : ℤ)
    extends A ≃+ A where
  scalarMap : RatFunc k ≃+* RatFunc k
  scalarMap_C (a : k) : scalarMap (RatFunc.C a) = RatFunc.C a
  scalarMap_X : scalarMap RatFunc.X = RatFunc.X ^ ε
  map_smul' (c : RatFunc k) (x : A) : toFun (c • x) = scalarMap c • toFun x
  map_mul' (x y : A) : toFun (x * y) = if anti then toFun y * toFun x else toFun x * toFun y

end QuantumGroup
