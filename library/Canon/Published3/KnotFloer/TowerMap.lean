/-
The numbers Vₛ of a knot complex.
-/
import Canon.KnotFloer.MappingCone
import Canon.Published3.HeegaardFloer.Tower

/-!
# The numbers `Vₛ`

The homology of each complex `A⁺ₛ` of a knot in the three-sphere contains one copy of the tower
`T⁺`, its part that is divisible by every power of `U`, and `vₛ` carries it to the homology of `B⁺`.
On the towers this map is multiplication by a power of `U`, whose exponent is the number `Vₛ`.

* `Published3.polynomialHomologyMap`: the map in homology of a chain map that commutes with `U`.
* `Published3.towerPart`: the part of a module over `R[U]` divisible by every power of `U`.
* `Published3.IsTowerPower f n`: on the towers the map `f` is multiplication by `U ^ n`.
* `Published3.knotV C s`: the number `Vₛ` of a knot complex.
-/

open HeegaardFloer KnotFloer Polynomial
open scoped Polynomial

noncomputable section

namespace Published3

variable {R : Type*} [CommRing R]

section Map

variable {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {U δ : Module.End R M} {U' δ' : Module.End R M'} (f : M →ₗ[R] M')

/-- A linear map that commutes with `U` is linear over the polynomials in `U`. -/
def polynomialMap (hU : ∀ v, f (U v) = U' (f v)) : Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
  LinearMap.ofAEval U ((Module.AEval'.of U').toLinearMap ∘ₗ f) fun v => by
    simp [hU, Module.AEval'.X_smul_of]

variable {f}

/-- A chain map carries cycles to cycles. -/
theorem polynomialMap_mem_stableCycles (hU : ∀ v, f (U v) = U' (f v))
    (hδ : ∀ v, f (δ v) = δ' (f v)) :
    ∀ w ∈ stableCycles U δ, polynomialMap f hU w ∈ stableCycles U' δ' := fun w hw P => by
  have h : (Module.AEval'.of U').symm (P • polynomialMap f hU w) =
      f ((Module.AEval'.of U).symm (P • w)) := by
    rw [← map_smul]
    rfl
  rw [h, ← hδ, hw P, map_zero]

/-- A chain map carries boundaries to boundaries. -/
theorem span_le_comap_polynomialMap (hU : ∀ v, f (U v) = U' (f v))
    (hδ : ∀ v, f (δ v) = δ' (f v)) :
    Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)) ≤
      (Submodule.span R[X] (Module.AEval'.of U' '' (LinearMap.range δ' : Set M'))).comap
        (polynomialMap f hU) := by
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨f u, rfl⟩, congrArg _ (hδ u).symm⟩

variable (f) in
/-- The map **induced in homology** by a chain map `f` that commutes with `U`: the class of a cycle
`v` goes to the class of `f v`.

See more: gainullin-knots-complements p.9 -/
def polynomialHomologyMap (hU : ∀ v, f (U v) = U' (f v)) (hδ : ∀ v, f (δ v) = δ' (f v)) :
    polynomialHomology U δ →ₗ[R[X]] polynomialHomology U' δ' :=
  Submodule.mapQ _ _ ((polynomialMap f hU).restrict (polynomialMap_mem_stableCycles hU hδ))
    fun _ hw => span_le_comap_polynomialMap hU hδ hw

end Map

/-- The part of a module over `R[U]` that is divisible by every power of `U`. -/
def towerPart (R V : Type*) [CommRing R] [AddCommGroup V] [Module R[X] V] : Submodule R[X] V :=
  ⨅ n : ℕ, LinearMap.range (LinearMap.lsmul R[X] V (X ^ n))

/-- The linear map `f` is **multiplication by `U ^ n` on the towers**: the parts of its source and
of its target that are divisible by every power of `U` are towers `T⁺`, and for some isomorphisms of
them with `T⁺` it is multiplication by `U ^ n`.

See more: ni-wu-cosmetic-surgeries-knots p.5 ; gainullin-knots-complements p.10 -/
def IsTowerPower {V W : Type*} [AddCommGroup V] [Module R[X] V] [AddCommGroup W] [Module R[X] W]
    (f : V →ₗ[R[X]] W) (n : ℕ) : Prop :=
  ∃ (e : PlusTower R ≃ₗ[R[X]] towerPart R V) (e' : PlusTower R ≃ₗ[R[X]] towerPart R W),
    ∀ t, f (e t) = e' ((X ^ n : R[X]) • t)

/-- The map from the homology of `A⁺ₛ` to that of `B⁺` that `vₛ` induces. -/
def verticalHomologyMap {G : Type*} (C : KnotComplex G) (s : ℤ) :
    polynomialHomology (aComplex C s).U (aComplex C s).differential →ₗ[(ZMod 2)[X]]
      polynomialHomology (bComplex C).U (bComplex C).differential :=
  polynomialHomologyMap (verticalMap C s).1 (fun v => LinearMap.congr_fun (verticalMap C s).2.2.1 v)
    fun v => LinearMap.congr_fun (verticalMap C s).2.1 v

/-- The number `Vₛ` of a knot complex `C`: on the towers, the map that `vₛ : A⁺ₛ → B⁺` induces in
homology is multiplication by `U ^ Vₛ`.

See more: ni-wu-cosmetic-surgeries-knots p.5 ; gainullin-knots-complements p.10
Convention: the number is zero when there is no such exponent, which does not happen for a knot in the three-sphere. -/
def knotV {G : Type*} (C : KnotComplex G) (s : ℤ) : ℕ :=
  sInf {n | IsTowerPower (verticalHomologyMap C s) n}

end Published3
