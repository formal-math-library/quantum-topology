import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TwistedQuantumDouble.CenterEquivalence
import Mathlib.RepresentationTheory.Basic

/-!
# Tests for the representations of the twisted quantum double

* The laws of the source on homogeneous vectors: `e (g, x)` takes the degree `a` to the degree
  `x a x⁻¹`, it acts on a product through `γ`, the associator is `ω (a, b, c)⁻¹`, the braiding
  moves the second vector by the degree of the first.
* Lines: for a central `g` and `μ` with `μ x * μ y = θ_g (x, y) * μ (x * y)` there is a
  one-dimensional object, and lines of different degrees have no non-zero morphism.
* The category is braided equivalent to the Drinfeld centre of `Vec_G^ω`, the category with
  the same `ω` and not its inverse.
* Group representations sit in degree `1`: their tensor product is the diagonal action and their
  braiding is the swap.
* The semion: for the non-trivial cocycle of the group with two elements the line of the
  generator with `μ = i` braids with itself by `i`, so the category is not symmetric; in no object
  does the generator act on the degree of the generator with square `1`.
* A cube root of unity `ζ`: the associator of the lines of degrees `1`, `1`, `2` is `ζ⁻¹`, and
  the self-braiding of the line of degree `1` has cube `ζ`, which tells `ω` from `ω⁻¹`.
-/

namespace TwistedQuantumDouble

namespace RepSanity

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

section General

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}
  {X Y Z : Rep ω hω}

/-- The elements `e (g, 1)` cut an object into degrees: they act as idempotents with sum `1`. -/
theorem rep_degrees (X : Rep ω hω) (v : X.carrier) :
    ∑ g : G, X.ρ (e ω (g, 1)) v = v ∧ ∀ g h : G,
      X.ρ (e ω (g, 1)) (X.ρ (e ω (h, 1)) v) = if g = h then X.ρ (e ω (h, 1)) v else 0 :=
  ⟨X.sum_proj v, fun g h => X.proj_proj g h v⟩

/-- The element `e (g, x)` takes the degree `a` into the degree `g`, and vanishes on it unless
`g = x a x⁻¹`. -/
theorem rep_conjugation {a g x : G} {v : X.carrier} (hv : X.ρ (e ω (a, 1)) v = v) :
    X.ρ (e ω (g, 1)) (X.ρ (e ω (g, x)) v) = X.ρ (e ω (g, x)) v ∧
      (g ≠ x * a * x⁻¹ → X.ρ (e ω (g, x)) v = 0) :=
  ⟨X.proj_op g x v, RepObj.op_eq_zero hv⟩

/-- A morphism commutes with the action. -/
theorem rep_hom_comm (f : X ⟶ Y) (a : TwistedQuantumDouble k G ω) (v : X.carrier) :
    f.1 (X.ρ a v) = Y.ρ a (f.1 v) :=
  LinearMap.congr_fun (f.2 a) v

/-- Morphisms are all the linear maps that commute with the action. -/
theorem rep_hom_exists (f : X.carrier →ₗ[k] Y.carrier)
    (h : ∀ a v, f (X.ρ a v) = Y.ρ a (f v)) : ∃ f' : X ⟶ Y, f'.1 = f :=
  ⟨⟨f, fun a => LinearMap.ext (h a)⟩, rfl⟩

/-- The action on a tensor product of homogeneous vectors is the coproduct: one term, with the
scalar `γ`. -/
theorem rep_tensor_action {a b : G} {v : X.carrier} {w : Y.carrier}
    (hv : X.ρ (e ω (a, 1)) v = v) (hw : Y.ρ (e ω (b, 1)) w = w) (g x : G) :
    (X ⊗ Y).ρ (e ω (g, x)) (v ⊗ₜ w) =
      if g = x * (a * b) * x⁻¹ then (gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) : k) •
        (X.ρ (e ω (x * a * x⁻¹, x)) v ⊗ₜ Y.ρ (e ω (x * b * x⁻¹, x)) w) else 0 :=
  RepObj.op_tensor_tmul hv hw g x

/-- The unit object is `k`, on which `e (g, x)` is `1` for `g = 1` and `0` otherwise. -/
theorem rep_unit_action (g x : G) (c : k) :
    (𝟙_ (Rep ω hω)).ρ (e ω (g, x)) c = if g = 1 then c else (0 : k) :=
  RepObj.op_trivial g x c

/-- The associator on homogeneous vectors is `ω (a, b, c)⁻¹`. -/
theorem rep_associator {a b c : G} {v : X.carrier} {w : Y.carrier} {z : Z.carrier}
    (hv : X.ρ (e ω (a, 1)) v = v) (hw : Y.ρ (e ω (b, 1)) w = w)
    (hz : Z.ρ (e ω (c, 1)) z = z) :
    (α_ X Y Z).hom.1 ((v ⊗ₜ w) ⊗ₜ z) = (((ω (a, b, c))⁻¹ : kˣ) : k) • (v ⊗ₜ (w ⊗ₜ z)) :=
  RepObj.associatorEquiv_tmul hv hw hz

/-- The unit constraints are those of vector spaces. -/
theorem rep_unitors (c : k) (v : X.carrier) :
    (λ_ X).hom.1 (c ⊗ₜ v) = c • v ∧ (ρ_ X).hom.1 (v ⊗ₜ c) = c • v :=
  ⟨TensorProduct.lid_tmul v c, TensorProduct.rid_tmul v c⟩

/-- The braiding on homogeneous vectors: the second vector is moved by the degree of the
first, then the two are swapped. -/
theorem rep_braiding {a b : G} {v : X.carrier} {w : Y.carrier}
    (hv : X.ρ (e ω (a, 1)) v = v) (hw : Y.ρ (e ω (b, 1)) w = w) :
    (β_ X Y).hom.1 (v ⊗ₜ w) = Y.ρ (e ω (a * b * a⁻¹, a)) w ⊗ₜ v :=
  RepObj.braidingEquiv_tmul hv hw

/-- An object is finite-dimensional. -/
theorem rep_finite (X : Rep ω hω) : Module.Finite k X.carrier :=
  X.finite

/-- The representations form a category with finite-dimensional spaces of morphisms, as the
category of modules of a finite-dimensional algebra does. -/
theorem rep_hom_finite (X Y : Rep ω hω) : Module.Finite k (X ⟶ Y) :=
  inferInstanceAs (Module.Finite k (RepObj.intertwiners X Y))

/-- Every double has a zero module. -/
theorem rep_exists_zero {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (ω : G × G × G → kˣ) (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) :
    ∃ X : Rep ω hω, ∀ f : X ⟶ X, f = 0 :=
  ⟨{ carrier := PUnit
     ρ := 0
     map_mul := fun _ _ => Subsingleton.elim _ _
     map_unit := Subsingleton.elim _ _ }, fun _ =>
    Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- Morphisms are added, scaled and composed as linear maps. -/
theorem rep_hom_operations (f f' : X ⟶ Y) (c : k) (g : Y ⟶ Z) :
    (f + f').1 = f.1 + f'.1 ∧ (c • f).1 = c • f.1 ∧ (f ≫ g).1 = g.1.comp f.1 ∧
      (𝟙 X : X ⟶ X).1 = LinearMap.id :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The zero action is no representation of a non-zero space: the unit acts as the identity. -/
theorem rep_action_ne_zero (X : Rep ω hω) {v : X.carrier} (hv : v ≠ 0) : X.ρ ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun X.map_unit v
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  exact hv h1.symm

/-- The bundle of the category: its objects are the representations, a morphism is determined
by its linear map, and its braiding is the action of the R-matrix followed by the swap. -/
theorem rep_bundle {X Y : (RepObj.bundle ω hω).1} :
    (RepObj.bundle ω hω).1 = RepObj ω hω ∧ (∀ f f' : X ⟶ Y, f.1 = f'.1 → f = f') ∧
      ∀ (a b : G) (v : X.carrier) (w : Y.carrier), X.ρ (e ω (a, 1)) v = v →
        Y.ρ (e ω (b, 1)) w = w →
        ((RepObj.bundle ω hω).2.2.2.2.2.braiding X Y).hom.1 (v ⊗ₜ w) =
          Y.ρ (e ω (a * b * a⁻¹, a)) w ⊗ₜ v :=
  ⟨rfl, fun _ _ => Subtype.ext, fun _ _ _ _ hv hw => RepObj.braidingEquiv_tmul hv hw⟩

/-- The tensor product is linear in each variable. -/
theorem rep_monoidalLinear :
    MonoidalPreadditive (RepObj ω hω) ∧ MonoidalLinear k (RepObj ω hω) :=
  ⟨inferInstance, inferInstance⟩

variable (hω)

/-- The one-dimensional object of a central degree `g` and scalars `μ` that multiply with the
factor `θ_g`. -/
def line (g : G) (hg : ∀ x, x * g = g * x) (μ : G → kˣ)
    (hμ : ∀ x y, μ x * μ y = theta ω g x y * μ (x * y)) : Rep ω hω :=
  { carrier := k
    ρ := (LinearMap.lsmul k k) ∘ₗ
      (e ω).constr k fun p => if p.1 = g then (μ p.2 : k) else 0
    map_mul := by
      intro s t
      refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
        (mul ω).compr₂ ((LinearMap.lsmul k k) ∘ₗ
            (e ω).constr k fun p => if p.1 = g then (μ p.2 : k) else 0) =
          (LinearMap.mul k (Module.End k k)).compl₁₂ ((LinearMap.lsmul k k) ∘ₗ
              (e ω).constr k fun p => if p.1 = g then (μ p.2 : k) else 0)
            ((LinearMap.lsmul k k) ∘ₗ
              (e ω).constr k fun p => if p.1 = g then (μ p.2 : k) else 0)) s) t
      refine (e ω).ext fun p => (e ω).ext fun q => LinearMap.ext fun c => ?_
      obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := q
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        Module.End.mul_apply, LinearMap.comp_apply, mul, Module.Basis.constr_basis,
        LinearMap.lsmul_apply, smul_eq_mul]
      by_cases hb : b = g
      · subst hb
        by_cases ha : a = b
        · subst ha
          rw [if_pos (by rw [hg]; group), map_smul, Module.Basis.constr_basis]
          simp only [if_true, smul_eq_mul]
          have h := congrArg Units.val (hμ x y)
          simp only [Units.val_mul] at h
          linear_combination -c * h
        · rw [if_neg (fun h => ha (by rw [h, hg]; group)), map_zero, if_neg ha]
          simp
      · by_cases ha : a = x * b * x⁻¹
        · have hne : a ≠ g := fun h => hb (by
            calc b = x⁻¹ * (x * b * x⁻¹) * x := by group
              _ = g := by rw [← ha, h, mul_assoc, ← hg]; group)
          rw [if_pos ha, map_smul, Module.Basis.constr_basis, if_neg hne, if_neg hne, if_neg hb]
          simp
        · rw [if_neg ha, map_zero, if_neg hb]
          simp
    map_unit := by
      have h1 : μ 1 = 1 := by
        have h := hμ 1 1
        rwa [theta_one_fst hω, one_mul, one_mul, mul_eq_left] at h
      refine LinearMap.ext fun c => ?_
      rw [unit, map_sum, LinearMap.sum_apply, Finset.sum_eq_single g]
      · rw [LinearMap.comp_apply, Module.Basis.constr_basis]
        simp [h1]
      · intro x _ hx
        rw [LinearMap.comp_apply, Module.Basis.constr_basis]
        simp [hx]
      · simp }

variable {hω} {g : G} {hg : ∀ x, x * g = g * x} {μ : G → kˣ}
  {hμ : ∀ x y, μ x * μ y = theta ω g x y * μ (x * y)}

/-- The action on a line. -/
theorem line_action (a x : G) (c : k) :
    (line hω g hg μ hμ).ρ (e ω (a, x)) c = (if a = g then (μ x : k) else 0) * c := by
  change ((e ω).constr k fun p => if p.1 = g then (μ p.2 : k) else 0) (e ω (a, x)) * c = _
  rw [Module.Basis.constr_basis]

/-- A line lies in its degree. -/
theorem line_degree (c : k) : (line hω g hg μ hμ).ρ (e ω (g, 1)) c = c := by
  have h1 : μ 1 = 1 := by
    have h := hμ 1 1
    rwa [theta_one_fst hω, one_mul, one_mul, mul_eq_left] at h
  rw [line_action, if_pos rfl, h1, Units.val_one, one_mul]

variable {h : G} {hh : ∀ x, x * h = h * x} {ν : G → kˣ}
  {hν : ∀ x y, ν x * ν y = theta ω h x y * ν (x * y)}

/-- Lines of different degrees have no non-zero morphism between them. -/
theorem line_hom_eq_zero (hgh : g ≠ h) (f : line hω g hg μ hμ ⟶ line hω h hh ν hν) : f = 0 := by
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  refine ((congrArg f.1 (line_degree (k := k) c).symm).trans (rep_hom_comm f (e ω (g, 1)) c)).trans
    ((line_action (k := k) g 1 (f.1 c)).trans ?_)
  rw [if_neg hgh]
  exact zero_mul (M₀ := k) _

/-- The braiding of two lines is the scalar `ν g`. -/
theorem line_braiding (c d : k) :
    (β_ (line hω g hg μ hμ) (line hω h hh ν hν)).hom.1 (c ⊗ₜ[k] d) = (ν g : k) • (d ⊗ₜ[k] c) := by
  refine (rep_braiding (line_degree c) (line_degree d)).trans ?_
  rw [show g * h * g⁻¹ = h by rw [hh]; group, smul_tmul']
  refine congrArg (fun t : k => t ⊗ₜ[k] c) ((line_action h g d).trans ?_)
  rw [if_pos rfl, smul_eq_mul]

/-- The double braiding of two lines is the scalar `μ h * ν g`. -/
theorem line_monodromy (c d : k) :
    ((β_ (line hω g hg μ hμ) (line hω h hh ν hν)).hom ≫
        (β_ (line hω h hh ν hν) (line hω g hg μ hμ)).hom).1 (c ⊗ₜ[k] d) =
      ((μ h * ν g : kˣ) : k) • (c ⊗ₜ[k] d) := by
  change (β_ (line hω h hh ν hν) (line hω g hg μ hμ)).hom.1
    ((β_ (line hω g hg μ hμ) (line hω h hh ν hν)).hom.1 (c ⊗ₜ[k] d)) = _
  refine (congrArg _ (line_braiding c d)).trans ((map_smul _ _ _).trans ?_)
  refine (congrArg _ (line_braiding d c)).trans ?_
  exact (smul_smul (α := k ⊗[k] k) _ _ _).trans (by rw [← Units.val_mul, mul_comm])

variable (hω)

/-- A representation of the group, as an object concentrated in degree `1`. -/
def ofRepresentation {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (σ : Representation k G V) : Rep ω hω :=
  { carrier := V
    ρ := (e ω).constr k fun p => if p.1 = 1 then σ p.2 else 0
    map_mul := by
      intro s t
      refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
        (mul ω).compr₂ ((e ω).constr k fun p => if p.1 = 1 then σ p.2 else 0) =
          (LinearMap.mul k (Module.End k V)).compl₁₂
            ((e ω).constr k fun p => if p.1 = 1 then σ p.2 else 0)
            ((e ω).constr k fun p => if p.1 = 1 then σ p.2 else 0)) s) t
      refine (e ω).ext fun p => (e ω).ext fun q => ?_
      obtain ⟨a, x⟩ := p
      obtain ⟨b, y⟩ := q
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul,
        Module.Basis.constr_basis]
      by_cases hb : b = 1
      · subst hb
        by_cases ha : a = 1
        · subst ha
          rw [if_pos (by group), map_smul, Module.Basis.constr_basis]
          simp [theta_one_base hω]
        · rw [if_neg (fun h => ha (by rw [h]; group)), map_zero, if_neg ha, zero_mul]
      · by_cases ha : a = x * b * x⁻¹
        · have hne : a ≠ 1 := fun h => hb (by rw [h] at ha; simpa using ha.symm)
          rw [if_pos ha, map_smul, Module.Basis.constr_basis, if_neg hne, if_neg hne, if_neg hb]
          simp
        · rw [if_neg ha, map_zero, if_neg hb, mul_zero]
    map_unit := by
      rw [unit, map_sum, Finset.sum_eq_single 1]
      · rw [Module.Basis.constr_basis, if_pos rfl, map_one]
      · intro x _ hx
        rw [Module.Basis.constr_basis, if_neg hx]
      · simp }

variable {hω} {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W]
  [Module k W] [Module.Finite k W] (σ : Representation k G V) (τ : Representation k G W)

/-- The action on a representation in degree `1`. -/
theorem ofRepresentation_action (a x : G) (v : V) :
    (ofRepresentation hω σ).ρ (e ω (a, x)) v = if a = 1 then σ x v else 0 := by
  change ((e ω).constr k fun p => if p.1 = 1 then σ p.2 else 0) (e ω (a, x)) v = _
  rw [Module.Basis.constr_basis]
  split_ifs <;> rfl

/-- The tensor product of group representations is the diagonal action, and their braiding is
the swap. -/
theorem ofRepresentation_tensor_braiding (x : G) (v : V) (w : W) :
    (ofRepresentation hω σ ⊗ ofRepresentation hω τ).ρ (e ω (1, x)) (v ⊗ₜ w) = σ x v ⊗ₜ τ x w ∧
      (β_ (ofRepresentation hω σ) (ofRepresentation hω τ)).hom.1 (v ⊗ₜ w) = w ⊗ₜ v := by
  have hv : (ofRepresentation hω σ).ρ (e ω (1, 1)) v = v := by
    rw [ofRepresentation_action, if_pos rfl, map_one]; rfl
  have hw : (ofRepresentation hω τ).ρ (e ω (1, 1)) w = w := by
    rw [ofRepresentation_action, if_pos rfl, map_one]; rfl
  constructor
  · rw [rep_tensor_action hv hw, if_pos (by group)]
    simp only [mul_one, mul_inv_cancel, ofRepresentation_action, if_true, gamma_one_fst hω,
      Units.val_one, one_smul]
    rfl
  · rw [rep_braiding hv hw]
    simp only [mul_one, inv_one, ofRepresentation_action, if_true, map_one]
    rfl

end General

section Semion

open TensorCat.VecG

/-- The non-trivial cocycle of the group with two elements. -/
def semionOmega : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
    ℂˣ :=
  fun p => semion.1.1 p.1 p.2.1 p.2.2

/-- It is a normalized 3-cocycle. -/
theorem semionOmega_normalized :
    IsNormalizedMulCocycle₃ fun a b c => semionOmega (a, b, c) :=
  ⟨semion.2.1, fun _ _ => if_neg fun e => one_ne_genTwo e.2.1⟩

/-- `θ` of the semion cocycle at the generator: `-1` on the pair of generators. -/
theorem theta_semionOmega (x y : Multiplicative (ZMod 2)) :
    theta semionOmega genTwo x y = if x = genTwo ∧ y = genTwo then -1 else 1 := by
  rcases eq_one_or_eq_genTwo x with rfl | rfl <;> rcases eq_one_or_eq_genTwo y with rfl | rfl <;>
    simp [theta, semionOmega, semion, one_ne_genTwo, genTwo_inv, genTwo_mul_genTwo]

/-- The semion: the line of the generator on which the generator acts by `i`. -/
def semionLine : Rep semionOmega semionOmega_normalized :=
  line semionOmega_normalized genTwo (fun _ => mul_comm _ _)
    (fun x => if x = genTwo then imagUnit else 1) fun x y => by
      rw [theta_semionOmega]
      rcases eq_one_or_eq_genTwo x with rfl | rfl <;>
        rcases eq_one_or_eq_genTwo y with rfl | rfl <;>
        simp [one_ne_genTwo, genTwo_mul_genTwo]
      exact Units.ext (by simp [imagUnit])

/-- The semion braids with itself by `i`. -/
theorem semion_braiding :
    (β_ semionLine semionLine).hom.1 ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
  refine (line_braiding (1 : ℂ) (1 : ℂ)).trans ?_
  rw [if_pos rfl]
  rfl

/-- The double braiding of the semion with itself is `-1`: the category is not symmetric. -/
theorem semion_monodromy :
    (β_ semionLine semionLine).hom ≫ (β_ semionLine semionLine).hom ≠ 𝟙 _ := by
  intro h
  have h1 : ((β_ semionLine semionLine).hom ≫ (β_ semionLine semionLine).hom).1
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by rw [h]; rfl
  have h2 : (-1 : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) := by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (line_monodromy (1 : ℂ) (1 : ℂ)).symm
    rw [if_pos rfl]
    simp [imagUnit]
  have h3 := congrArg (TensorProduct.lid ℂ ℂ) h2
  simp at h3
  norm_num at h3

/-- In no object does the generator act on its own degree with square `1`: the square is
`-1`. -/
theorem semion_op_sq (X : Rep semionOmega semionOmega_normalized) (v : X.carrier)
    (hv : X.ρ (e semionOmega (genTwo, 1)) v = v) :
    X.ρ (e semionOmega (genTwo, genTwo)) (X.ρ (e semionOmega (genTwo, genTwo)) v) = -v := by
  refine (X.op_op genTwo genTwo genTwo genTwo v).trans ?_
  rw [if_pos (by group), theta_semionOmega, if_pos ⟨rfl, rfl⟩, genTwo_mul_genTwo]
  change ((-1 : ℂˣ) : ℂ) • X.ρ (e semionOmega (genTwo, 1)) v = -v
  rw [hv]
  simp

end Semion

section Cubic

variable {k : Type u} [Field k] {η : kˣ} (h₁ : η ^ (3 * 3) = 1)

/-- The cocycle of the cube root of unity `ζ = η ^ 3` on the group with three elements. -/
def cubicOmega (η : kˣ) :
    Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × Multiplicative (ZMod 3) → kˣ :=
  fun p => cyclicAssoc η p.1 p.2.1 p.2.2

include h₁ in
/-- It is a normalized 3-cocycle. -/
theorem cubicOmega_normalized :
    IsNormalizedMulCocycle₃ fun a b c => cubicOmega η (a, b, c) := by
  refine ⟨fun a b c d => ?_, fun g h => ?_⟩
  · simp only [cubicOmega, cyclicAssoc, ← pow_add]
    rw [pow_eq_pow_iff_modEq]
    have hdvd : orderOf η ∣ 9 := orderOf_dvd_of_pow_eq_one h₁
    refine Nat.ModEq.of_dvd hdvd ?_
    revert a b c d
    decide
  · simp only [cubicOmega, cyclicAssoc]
    rw [show ((1 : Multiplicative (ZMod 3)).toAdd.val + h.toAdd.val) / 3 = 0 from
      Nat.div_eq_of_lt (by simpa using ZMod.val_lt h.toAdd), mul_zero, mul_zero, pow_zero]

include h₁ in
/-- The scalars `η ^ x` multiply with the factor `θ_1`. -/
theorem cubic_theta (x y : Multiplicative (ZMod 3)) :
    η ^ x.toAdd.val * η ^ y.toAdd.val =
      theta (cubicOmega η) (Multiplicative.ofAdd 1) x y * η ^ (x * y).toAdd.val := by
  have hdvd : orderOf η ∣ 9 := orderOf_dvd_of_pow_eq_one h₁
  simp only [theta, cubicOmega, cyclicAssoc]
  rw [mul_right_comm, eq_mul_inv_iff_mul_eq]
  simp only [← pow_add]
  rw [pow_eq_pow_iff_modEq]
  refine Nat.ModEq.of_dvd hdvd ?_
  revert x y
  decide

/-- The line of degree `1` on which `x` acts by `η ^ x`. -/
def cubicLine : Rep (cubicOmega η) (cubicOmega_normalized h₁) :=
  line (cubicOmega_normalized h₁) (Multiplicative.ofAdd 1) (fun _ => mul_comm _ _)
    (fun x => η ^ x.toAdd.val) (cubic_theta h₁)

/-- The associator on the degrees `1`, `1`, `2` is `ζ⁻¹` and the self-braiding of the line of
degree `1` is `η`, a cube root of `ζ`. -/
theorem cubic_values {X : Rep (cubicOmega η) (cubicOmega_normalized h₁)} (c : k) (z : X.carrier)
    (hz : X.ρ (e (cubicOmega η) (Multiplicative.ofAdd 2, 1)) z = z) :
    (α_ (cubicLine h₁) (cubicLine h₁) X).hom.1 ((c ⊗ₜ[k] c) ⊗ₜ[k] z) =
        (((η ^ 3)⁻¹ : kˣ) : k) • (c ⊗ₜ[k] (c ⊗ₜ[k] z)) ∧
      (β_ (cubicLine h₁) (cubicLine h₁)).hom.1 (c ⊗ₜ[k] c) = (η : k) • (c ⊗ₜ[k] c) := by
  have hc : (cubicLine h₁).ρ (e (cubicOmega η) (Multiplicative.ofAdd 1, 1)) c = c :=
    line_degree (hg := fun _ => mul_comm _ _) (hμ := cubic_theta h₁) c
  refine ⟨(rep_associator (X := cubicLine h₁) (Y := cubicLine h₁) hc hc hz).trans ?_, ?_⟩
  · have h3 : cubicOmega η (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 2) = η ^ 3 := by
      simp only [cubicOmega, cyclicAssoc, toAdd_ofAdd, show (1 : ZMod 3).val = 1 from rfl,
        show (2 : ZMod 3).val = 2 from rfl]
    rw [h3]
    rfl
  · unfold cubicLine
    refine (line_braiding c c).trans ?_
    rw [toAdd_ofAdd, show (1 : ZMod 3).val = 1 from rfl, pow_one]

/-- In every representation the cube of the action of the degree `1` on the vectors of its own
degree is the cube root of unity `ζ` of the cocycle itself, not its inverse. -/
theorem cubic_op_cube (X : Rep (cubicOmega η) (cubicOmega_normalized h₁)) (v : X.carrier)
    (hv : X.ρ (e (cubicOmega η) (Multiplicative.ofAdd 1, 1)) v = v) :
    let T := X.ρ (e (cubicOmega η) (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1))
    T (T (T v)) = ((η ^ 3 : kˣ) : k) • v := by
  intro T
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have e1 : T v = X.op g g v := rfl
  have e2 : T (T v) = (theta (cubicOmega η) g g g : k) • X.op g (g * g) v := by
    rw [e1]
    refine (X.op_op g g g g v).trans ?_
    rw [if_pos (by decide)]
  have e3 : T (T (T v)) =
      ((theta (cubicOmega η) g g g * theta (cubicOmega η) g g (g * g) : kˣ) : k) • v := by
    rw [e2, map_smul]
    refine (congrArg _ ((X.op_op g g g (g * g) v).trans (if_pos (by decide)))).trans ?_
    rw [smul_smul, ← Units.val_mul, show g * (g * g) = 1 by decide]
    exact congrArg _ hv
  rw [e3]
  congr 2
  simp only [theta, cubicOmega, cyclicAssoc, g]
  rw [show ((Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd 1) =
    Multiplicative.ofAdd 2 by decide]
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv, show (1 : ZMod 3).val = 1 from rfl,
    show (2 : ZMod 3).val = 2 from rfl, show (-2 + 1 + 2 : ZMod 3).val = 1 from rfl,
    show (-1 + 1 + 1 : ZMod 3).val = 1 from rfl,
    show (-(1 + 2) + 1 + (1 + 2) : ZMod 3).val = 1 from rfl]
  norm_num

/-- Some non-zero object of a braided linear monoidal category braids with itself by the scalar
`c`. -/
def HasSelfBraiding {k : Type u} [Field k]
    (B : (C : Type (u + 1)) × (_ : Category.{u} C) × (_ : Preadditive C) ×
      (_ : Linear k C) × (_ : MonoidalCategory C) × BraidedCategory C) (c : k) : Prop :=
  letI := B.2.1
  letI := B.2.2.1
  letI := B.2.2.2.1
  letI := B.2.2.2.2.1
  letI := B.2.2.2.2.2
  ∃ X : B.1, 𝟙 X ≠ 0 ∧ (β_ X X).hom = c • 𝟙 (X ⊗ X)

/-- Some non-zero representation braids with itself by `η`, a cube root of the cube root of unity
`ζ` of the cocycle. For the inverse cocycle there is none unless `ζ = ζ⁻¹`. -/
theorem cubic_exists_selfBraiding :
    HasSelfBraiding (RepObj.bundle (cubicOmega η) (cubicOmega_normalized h₁)) (η : k) := by
  refine ⟨cubicLine h₁, fun h => one_ne_zero (α := k)
    (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k)), ?_⟩
  refine Subtype.ext (TensorProduct.ext' fun (c : k) (d : k) => ?_)
  unfold cubicLine
  refine (line_braiding c d).trans ?_
  rw [toAdd_ofAdd, show (1 : ZMod 3).val = 1 from rfl, pow_one]
  have e : (d ⊗ₜ[k] c : k ⊗[k] k) = c ⊗ₜ[k] d :=
    (TensorProduct.lid k k).injective (by simp [mul_comm])
  exact congrArg ((η : k) • ·) e

/-- The same with the instances of `Rep`: it is the category of `ω`, neither that of `ω⁻¹` nor
that of the untwisted double. -/
theorem rep_exists_selfBraiding :
    HasSelfBraiding
      ⟨Rep (cubicOmega η) (cubicOmega_normalized h₁), Rep.instCategory _ _,
        Rep.instPreadditive _ _, Rep.instLinear _ _, Rep.instMonoidalCategory _ _,
        Rep.instBraidedCategory _ _⟩ (η : k) :=
  cubic_exists_selfBraiding h₁

end Cubic

section Centre

variable {k : Type u} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]

open TensorCat in
/-- `Rep D^ω G` is braided equivalent to the Drinfeld centre of `Vec_G^ω`. -/
theorem rep_equivalent_centre (ω : mulCocycles₃ G kˣ)
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c) :
    IsBraidedEquivalent k (Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
      (DrinfeldCenter (VecG k ω)) :=
  isBraidedEquivalent_rep_drinfeldCenter hω

open TensorCat in
/-- The simples are as many as the pairs of a class and a character of its centralizer: for the
trivial cocycle of the group with two elements there are four, up to isomorphism. -/
theorem rep_four_simples {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    (hω : IsNormalizedMulCocycle₃ fun a b c : Multiplicative (ZMod 2) =>
      (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ).1 a b c) :
    ∃ X : ZMod 2 × ZMod 2 →
        Rep (fun p => (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ).1 p.1 p.2.1 p.2.2) hω,
      (∀ t, Simple (X t)) ∧ (∀ s t, Nonempty (X s ≅ X t) → s = t) ∧
        ∀ Y, Simple Y → ∃ t, Nonempty (X t ≅ Y) := by
  obtain ⟨F, hb, hT, hF⟩ :=
    rep_equivalent_centre (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ) hω
  obtain ⟨X, hs, hu, -⟩ := VecG.exists_toric_simples_drinfeldCenter k h2
  have : F.Additive := hT.1
  let i : ∀ t, F.obj (F.objPreimage (X t)) ≅ X t := fun t => F.objObjPreimageIso (X t)
  refine ⟨fun t => F.objPreimage (X t), fun t => ?_, fun s t ⟨j⟩ => ?_, fun Y hY => ?_⟩
  · have : Simple (X t) := hs t
    have : Simple (F.obj (F.objPreimage (X t))) := Simple.of_iso (i t)
    have := simple_obj F.inv (F.obj (F.objPreimage (X t)))
    exact @Simple.of_iso _ _ _ _ ((F.asEquivalence.functor ⋙ F.asEquivalence.inverse).obj _) this
      (F.asEquivalence.unitIso.app _)
  · exact (hu (X s) (hs s)).unique ⟨Iso.refl _⟩ ⟨(i s).symm ≪≫ F.mapIso j ≪≫ i t⟩
  · obtain ⟨t, ⟨j⟩, -⟩ := hu (F.obj Y) (simple_obj F Y)
    exact ⟨t, ⟨F.preimageIso (i t ≪≫ j.symm)⟩⟩

end Centre

end

end RepSanity

end TwistedQuantumDouble
