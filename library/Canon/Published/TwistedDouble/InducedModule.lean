/-
The module over `D^ω G` induced from a projective representation of a centralizer.
-/
import Canon.Lemmas.FurtherTheory.TwistedDoubleTheta
import Canon.Published.TwistedDouble.StabilizerCocycle
import Canon.RepresentationTheory.FiniteGroup.TwistedFDRep
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleModule

/-!
# Modules over the twisted quantum double induced from centralizers

Let `G` be a finite group, `ω` a normalized 3-cocycle of `G` with values in the units of a field
`k`, and `V` an `α_g`-projective representation of the centralizer of an element `g` of `G`. The
*induced module* over the twisted quantum double `D^ω G` is the direct sum of copies of `V`, one for
each conjugate of `g`, on which `G` acts by permuting the copies and by `V`.

No representatives of the cosets of the centralizer are chosen: a vector of the induced module is a
function `f` from `G` to `V` whose values on a coset `C(g) x` determine each other, and `f x` is the
component of degree `x⁻¹ g x`, moved to the degree `g` by `x`.

## Main definitions

* `Published.TwistedDouble.inducedSpace ω g V`: the vector space of the induced module.
* `Published.TwistedDouble.inducedModule g V hω`: the induced module.
-/

universe u

open FurtherTheory.TwistedDouble groupCohomology RepresentationTheory TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G] {ω : G × G × G → kˣ}

variable (ω) in
/-- The vector space of the module induced from an `α_g`-projective representation `V` of the
centralizer of `g`: the functions `f` from `G` to `V` such that `ρ c (f x) = θ_g (c, x) f (c x)` for
`c` in the centralizer of `g`, where `θ_g` is the scalar of the product of `D^ω G`. -/
def inducedSpace (g : G) (V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g})
    (stabilizerCocycle ω g)) : Submodule k (G → V.V) where
  carrier := {f | ∀ (c : Subgroup.centralizer {g}) (x : G),
    (V.ρ c : V.V →ₗ[k] V.V) (f x) = (theta ω g c x : k) • f (c * x)}
  add_mem' hf hf' c x := by
    rw [Pi.add_apply, Pi.add_apply, map_add, hf c x, hf' c x, smul_add]
  zero_mem' c x := by rw [Pi.zero_apply, Pi.zero_apply, map_zero, smul_zero]
  smul_mem' a f hf c x := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf c x, smul_comm]

variable [DecidableEq G] {g : G}
  {V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)}

/-- The action of the basis element `e (h, y)` of `D^ω G` on the induced module: the value at `x` of
the image of `f` is `θ_g (x, y) f (x y)` if `g = x h x⁻¹`, and zero otherwise. -/
def inducedOp (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (h y : G) :
    inducedSpace ω g V →ₗ[k] inducedSpace ω g V where
  toFun f := ⟨fun x => if g = x * h * x⁻¹ then (theta ω g x y : k) • f.1 (x * y) else 0, by
    intro c x
    have hc : g = c * x * h * (c * x)⁻¹ ↔ g = x * h * x⁻¹ := by
      rw [show (c : G) * x * h * (c * x)⁻¹ = c * (x * h * x⁻¹) * (c : G)⁻¹ by group,
        eq_mul_inv_iff_mul_eq, ← Subgroup.mem_centralizer_singleton_iff.1 c.2, mul_right_inj]
    have hg : (c : G)⁻¹ * g * c = g := by
      rw [mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 c.2, inv_mul_cancel_left]
    have key := congrArg Units.val (theta_assoc hω g c x y)
    rw [hg, Units.val_mul, Units.val_mul] at key
    simp only [hc]
    split_ifs
    · rw [map_smul, f.2 c (x * y), smul_smul, smul_smul, key, mul_assoc (c : G)]
    · rw [map_zero, smul_zero]⟩
  map_add' f f' := by
    ext x
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' a f := by
    ext x
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_ite, smul_zero]
    rw [smul_comm]

theorem inducedOp_apply (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (h y x : G)
    (f : inducedSpace ω g V) : (inducedOp hω h y f).1 x =
      if g = x * h * x⁻¹ then (theta ω g x y : k) • f.1 (x * y) else 0 :=
  rfl

/-- The operators of two basis elements compose as the basis elements multiply. -/
theorem inducedOp_inducedOp (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))
    (h y h' y' : G) (f : inducedSpace ω g V) : inducedOp hω h y (inducedOp hω h' y' f) =
      if h = y * h' * y⁻¹ then (theta ω h y y' : k) • inducedOp hω h (y * y') f else 0 := by
  ext x
  rw [inducedOp_apply, inducedOp_apply]
  by_cases hh : g = x * h * x⁻¹
  · have hx : x⁻¹ * g * x = h := by rw [hh]; group
    have hiff : g = x * y * h' * (x * y)⁻¹ ↔ h = y * h' * y⁻¹ := by
      rw [← hx]
      constructor <;> intro e
      · rw [e]; group
      · rw [show x * y * h' * (x * y)⁻¹ = x * (y * h' * y⁻¹) * x⁻¹ by group, ← e]; group
    rw [if_pos hh]
    by_cases hh' : h = y * h' * y⁻¹
    · have key := congrArg Units.val (theta_assoc hω g x y y')
      rw [hx, Units.val_mul, Units.val_mul] at key
      rw [if_pos (hiff.2 hh'), if_pos hh', Submodule.coe_smul, Pi.smul_apply, inducedOp_apply,
        if_pos hh, smul_smul, smul_smul, key, mul_assoc x]
    · rw [if_neg (mt hiff.1 hh'), if_neg hh', smul_zero]
      rfl
  · rw [if_neg hh]
    split_ifs
    · rw [Submodule.coe_smul, Pi.smul_apply, inducedOp_apply, if_neg hh, smul_zero]
    · rfl

variable [Fintype G]

variable (g V) in
/-- The module over the twisted quantum double `D^ω G` induced from an `α_g`-projective
representation `V` of the centralizer of `g`: the direct sum of copies of `V`, one for each conjugate
of `g`. A vector is a function `f` from `G` to `V` in `inducedSpace ω g V`, whose value `f x` is the
component of degree `x⁻¹ g x`, moved to the degree `g` by `x`, and `e (h, y)` maps `f` to the
function with the value `θ_g (x, y) f (x y)` at the elements `x` such that `g = x h x⁻¹` and zero
elsewhere.

See more: mignard-schauenburg-modular-categories-are p.5 ; naidu-nikshych-lagrangian-subcategories-braided p.16 -/
def inducedModule (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) : RepObj ω hω where
  carrier := inducedSpace ω g V
  ρ := (e ω).constr k fun p => inducedOp hω p.1 p.2
  map_mul s t := by
    refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
      (mul ω).compr₂ ((e ω).constr k fun p => inducedOp hω p.1 p.2) =
        (LinearMap.mul k (Module.End k (inducedSpace ω g V))).compl₁₂
          ((e ω).constr k fun p => inducedOp hω p.1 p.2)
          ((e ω).constr k fun p => inducedOp hω p.1 p.2)) s) t
    refine (e ω).ext fun p => (e ω).ext fun q => LinearMap.ext fun f => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Module.End.mul_apply, mul, Module.Basis.constr_basis]
    rw [inducedOp_inducedOp]
    split_ifs
    · rw [map_smul, Module.Basis.constr_basis]
      rfl
    · rw [map_zero]
      rfl
  map_unit := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    simp only [unit, map_sum, Module.Basis.constr_basis, LinearMap.sum_apply]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (x⁻¹ * g * x)]
    · rw [inducedOp_apply, if_pos (by group), theta_one_snd hω, Units.val_one, one_smul, mul_one]
      rfl
    · intro h _ hh
      rw [inducedOp_apply, if_neg fun e => hh (by rw [e]; group)]
    · intro h
      exact absurd (Finset.mem_univ _) h

end Published.TwistedDouble
