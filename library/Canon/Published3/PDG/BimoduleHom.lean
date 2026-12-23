/-
The functor of maps out of a p-DG bimodule.
-/
import Canon.Published3.PDG.Bimodule
import Canon.Published3.PDG.HomComplex

/-!
# The hom functor of a p-DG bimodule

For a p-DG `(A, B)`-bimodule `X` and a p-DG module `M` over `A` the p-complex `HOM_A(X, M)` is a
p-DG module over `B`.

## Main definitions

* `Published3.PDG.Bimodule.hom X M`: the p-DG module `HOM_A(X, M)` over `B`.
* `Published3.PDG.Bimodule.homFunctor X`: the functor `HOM_A(X, -)`.
-/

noncomputable section

open CategoryTheory MulOpposite

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ}

namespace Bimodule

variable (X : Bimodule A B) (M : PDG.Mod A)

/-- The right action of `b` on `X` as a map of `A`-modules. -/
def rightMul (b : B.carrier) : X.carrier →ₗ[A.carrier] X.carrier where
  toFun x := op b • x
  map_add' := smul_add (op b)
  map_smul' a x := (smul_comm a (op b) x).symm

/-- The composition with the right action of a homogeneous element is homogeneous. -/
theorem comp_rightMul_mem {i j : ℤ} {b : B.carrier} (hb : b ∈ B.grading i)
    {f : X.carrier →ₗ[A.carrier] M.carrier} (hf : f ∈ mapsOfDegree X.toMod M j) :
    f.comp (X.rightMul b) ∈ mapsOfDegree X.toMod M (i + j) := fun l x hx => by
  rw [← add_assoc]
  exact hf _ _ (X.op_smul_mem hx hb)

/-- The composition with the right action keeps finite sums of homogeneous maps. -/
theorem comp_rightMul_mem_gradedHom (b : B.carrier) {f : X.carrier →ₗ[A.carrier] M.carrier}
    (hf : f ∈ gradedHom X.toMod M) : f.comp (X.rightMul b) ∈ gradedHom X.toMod M := by
  induction hf using Submodule.iSup_induction' with
  | zero => rw [LinearMap.zero_comp]; exact zero_mem _
  | add f g _ _ hf hg => rw [LinearMap.add_comp]; exact add_mem hf hg
  | mem j f hf =>
    induction b using B.isPDGAlgebra.isInternal.induction_on with
    | zero =>
      rw [show X.rightMul 0 = 0 from LinearMap.ext fun x => zero_smul B.carrierᵐᵒᵖ x,
        LinearMap.comp_zero]
      exact zero_mem _
    | add b c hb hc =>
      rw [show X.rightMul (b + c) = X.rightMul b + X.rightMul c from
        LinearMap.ext fun x => add_smul (op b) (op c) x, LinearMap.comp_add]
      exact add_mem hb hc
    | mem i b hb => exact Submodule.mem_iSup_of_mem (i + j) (X.comp_rightMul_mem M hb hf)

/-- The left action of `B` on the maps out of `X`: `(b f)(x) = f (x b)`. -/
def homAction : B.carrier →+* Module.End k (gradedHom X.toMod M) where
  toFun b :=
    { toFun := fun f => ⟨f.1.comp (X.rightMul b), X.comp_rightMul_mem_gradedHom M b f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x =>
    congrArg f.1 (one_smul B.carrierᵐᵒᵖ x)
  map_mul' b c := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x =>
    congrArg f.1 (mul_smul (op c) (op b) x)
  map_zero' := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x =>
    (congrArg f.1 (zero_smul B.carrierᵐᵒᵖ x)).trans (map_zero f.1)
  map_add' b c := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x =>
    (congrArg f.1 (add_smul (op b) (op c) x)).trans (map_add f.1 _ _)

/-- The **p-DG module `HOM_A(X, M)`** over `B` of a p-DG `(A, B)`-bimodule `X` and a p-DG module `M`
over `A`: the p-complex of the finite sums of homogeneous maps of `A`-modules `f : X → M`, with the
action `(b f)(x) = f (x b)`.

See more: khovanov-qi-approach-categorification-some p.21
See more: khovanov-qi-approach-categorification-some p.18 -/
def hom [Fact p.Prime] [CharP k p] : PDG.Mod B :=
  letI : Module B.carrier (homComplex X.toMod M).carrier :=
    Module.compHom (gradedHom X.toMod M) (X.homAction M)
  haveI : IsScalarTower k B.carrier (homComplex X.toMod M).carrier := ⟨fun c b f => Subtype.ext <|
    LinearMap.ext fun x => by
      show f.1 (op (c • b) • x) = c • f.1 (op b • x)
      rw [op_smul, smul_assoc, LinearMap.map_smul_of_tower]⟩
  { carrier := (homComplex X.toMod M).carrier
    grading := (homComplex X.toMod M).grading
    d := (homComplex X.toMod M).d
    isInternal := (homComplex X.toMod M).isInternal
    smul_mem := fun _ _ _ _ hb hf => X.comp_rightMul_mem M hb hf
    map_mem := (homComplex X.toMod M).map_mem
    leibniz := fun b f => Subtype.ext <| LinearMap.ext fun x => by
      show M.d (f.1 (op b • x)) - f.1 (op b • X.d x) =
        f.1 (op (B.d b) • x) + (M.d (f.1 (op b • x)) - f.1 (X.d (op b • x)))
      rw [X.leibniz_op, map_add]
      abel
    pow_eq_zero := (homComplex X.toMod M).pow_eq_zero }

variable {M} {N : PDG.Mod A}

/-- The composition with a map of `A`-modules of degree `i` raises degrees by `i`. -/
theorem comp_mem {i j : ℤ} {g : M.carrier →ₗ[A.carrier] N.carrier} (hg : g ∈ mapsOfDegree M N i)
    {f : X.carrier →ₗ[A.carrier] M.carrier} (hf : f ∈ mapsOfDegree X.toMod M j) :
    g.comp f ∈ mapsOfDegree X.toMod N (j + i) := fun l x hx => by
  rw [← add_assoc]
  exact hg _ _ (hf l x hx)

/-- The composition with a homogeneous map keeps finite sums of homogeneous maps. -/
theorem comp_mem_gradedHom {i : ℤ} {g : M.carrier →ₗ[A.carrier] N.carrier}
    (hg : g ∈ mapsOfDegree M N i) {f : X.carrier →ₗ[A.carrier] M.carrier}
    (hf : f ∈ gradedHom X.toMod M) : g.comp f ∈ gradedHom X.toMod N := by
  induction hf using Submodule.iSup_induction' with
  | zero => rw [LinearMap.comp_zero]; exact zero_mem _
  | add f h _ _ hf hh => rw [LinearMap.comp_add]; exact add_mem hf hh
  | mem j f hf => exact Submodule.mem_iSup_of_mem (j + i) (X.comp_mem hg hf)

variable [Fact p.Prime] [CharP k p]

/-- The composition with a homogeneous map of `A`-modules, as a map of `B`-modules. -/
def homComp {i : ℤ} {g : M.carrier →ₗ[A.carrier] N.carrier} (hg : g ∈ mapsOfDegree M N i) :
    (X.hom M).carrier →ₗ[B.carrier] (X.hom N).carrier where
  toFun f := ⟨g.comp f.1, X.comp_mem_gradedHom hg f.2⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' _ _ := rfl

/-- The **hom functor** of a p-DG `(A, B)`-bimodule `X`, from the p-DG modules over `A` to those
over `B`: it takes `M` to `HOM_A(X, M)` and a morphism `g` to the composition `f ↦ g ∘ f`.

See more: khovanov-qi-approach-categorification-some p.21 -/
def homFunctor : PDG.Mod A ⥤ PDG.Mod B where
  obj M := X.hom M
  map {M N} g :=
    { toLinearMap := X.homComp (i := 0) (g := g.toLinearMap) fun j m hm =>
        (add_zero j).symm ▸ g.map_mem j m hm
      map_mem := fun i f hf => fun j x hx => g.map_mem _ _ (hf j x hx)
      map_d := fun f => Subtype.ext <| LinearMap.ext fun x => by
        show g.toLinearMap (M.d (f.1 x) - f.1 (X.d x)) =
          N.d (g.toLinearMap (f.1 x)) - g.toLinearMap (f.1 (X.d x))
        rw [map_sub, g.map_d] }
  map_id _ := rfl
  map_comp _ _ := rfl

end Bimodule

end Published3.PDG
