/-
Tests for the labels of the simple modules over the twisted double.
-/
import Canon.Lemmas.Links.TwistedDouble.LineRep
import Canon.Lemmas.Links.TwistedDouble.SimpleLabelEquiv
import Canon.Published.TwistedDouble.InflatedCocycle
import Canon.Published.TwistedDouble.SimpleLabel
import Mathlib

/-!
# Tests for the labels of the simple modules over the twisted quantum double

* Every simple module has exactly one label, up to isomorphism. In a module with the label `(g, χ)` the
  centralizer of `g` acts on the vectors of degree `g` by `χ`.
* The twisted doubles of a cyclic group of order `n` with the powers of the standard 3-cocycle have
  `n ^ 2` simple modules.
-/

namespace Published.TwistedDouble

namespace SimpleLabelSanity

open CategoryTheory groupCohomology Multiplicative RepresentationTheory TwistedQuantumDouble

section General

variable {k G : Type} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}}
  (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))

/-- Property. Simple modules with different labels are not isomorphic. -/
theorem simpleClass_injective : Function.Injective (SimpleLabel.simpleClass (r := r) hω) :=
  (SimpleLabel.simpleClass_bijective hω).1

/-- Property. Every simple module has a label. -/
theorem simpleClass_surjective : Function.Surjective (SimpleLabel.simpleClass (r := r) hω) :=
  (SimpleLabel.simpleClass_bijective hω).2

variable {hω} in
/-- Property. A simple module with the label `(g, χ)` contains `χ` as the space of its vectors of degree
`g`, on which an element `x` of the centralizer of `g` acts as `e (g, x)`. -/
theorem exists_component_of_simpleClass (c : ConjClasses G)
    (V : TwistedFDRep.Obj.{0, 0, 0} k (Subgroup.centralizer {r.1 c}) (stabilizerCocycle ω (r.1 c)))
    [Simple V] (X : RepObj ω hω) [Simple X]
    (h : SimpleLabel.simpleClass hω ⟨c, TensorCat.SimpleClass.mk V⟩ = TensorCat.SimpleClass.mk X) :
    ∃ f : V.V →ₗ[k] X.carrier, Function.Injective f ∧
      (∀ w, w ∈ LinearMap.range f ↔ X.ρ (e ω (r.1 c, 1)) w = w) ∧
      ∀ (x : Subgroup.centralizer {r.1 c}) (v : V.V),
        f ((V.ρ x : V.V →ₗ[k] V.V) v) = X.ρ (e ω (r.1 c, (x : G))) (f v) := by
  obtain ⟨f⟩ : Nonempty (inducedModule (r.1 c) V hω ≅ X) :=
    Quotient.exact (s := TensorCat.simpleSetoid (RepObj ω hω)) h
  let i : V ≅ stabilizerRep X (r.1 c) :=
    (stabilizerRepInducedIso hω (r.1 c) V).symm ≪≫ stabilizerIso f (r.1 c)
  let j : V.V →ₗ[k] component X (r.1 c) := TwistedFDRep.toLinearMap i.hom
  let j' : component X (r.1 c) →ₗ[k] V.V := TwistedFDRep.toLinearMap i.inv
  have h₁ (v : V.V) : j' (j v) = v :=
    LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap i.hom_inv_id) v
  have h₂ (w : component X (r.1 c)) : j (j' w) = w :=
    LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap i.inv_hom_id) w
  refine ⟨(component X (r.1 c)).subtype ∘ₗ j,
    Subtype.val_injective.comp (Function.LeftInverse.injective h₁), fun w => ⟨?_, fun hw => ?_⟩,
    fun x v => ?_⟩
  · rintro ⟨v, rfl⟩
    exact mem_component.1 (j v).2
  · exact ⟨j' ⟨w, mem_component.2 hw⟩, congrArg Subtype.val (h₂ _)⟩
  · exact congrArg Subtype.val
      (LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ i.hom x) v)

end General

section Abelian

/-- For a coboundary the number of projective representations of dimension one is that of the
characters. -/
theorem card_scalars {L : Type} [CommGroup L] [Finite L] {ψ : L → L → ℂˣ} (μ₀ : L → ℂˣ)
    (h₀ : ∀ x y, μ₀ x * μ₀ y = ψ x y * μ₀ (x * y)) :
    Nat.card {μ : L → ℂˣ // ∀ x y, μ x * μ y = ψ x y * μ (x * y)} = Nat.card L := by
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity L ℂ]
  refine Nat.card_congr
    { toFun := fun μ => MonoidHom.mk' (fun x => (μ₀ x)⁻¹ * μ.1 x) fun x y => ?_
      invFun := fun χ => ⟨fun x => μ₀ x * χ x, fun x y => ?_⟩
      left_inv := fun μ => Subtype.ext (funext fun x => mul_inv_cancel_left _ _)
      right_inv := fun χ => MonoidHom.ext fun x => inv_mul_cancel_left _ _ }
  · have h : ψ x y * μ₀ (x * y) * (μ.1 x * μ.1 y) = μ₀ x * μ₀ y * (ψ x y * μ.1 (x * y)) := by
      rw [h₀, μ.2]
    rw [mul_assoc, mul_left_comm (μ₀ x * μ₀ y), mul_right_inj] at h
    rw [mul_mul_mul_comm, ← mul_inv, inv_mul_eq_iff_eq_mul, mul_left_comm, eq_comm,
      inv_mul_eq_iff_eq_mul, h]
  · simp only [map_mul]
    rw [mul_mul_mul_comm, h₀, mul_assoc]

/-- Value. For a commutative group `G` of order `n` whose 2-cocycles `α_g` are coboundaries there are
`n ^ 2` labels. -/
theorem card_simpleLabel {G : Type} [CommGroup G] [Finite G] {ω : G × G × G → ℂˣ}
    (r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c})
    (μ : ∀ g : G, Subgroup.centralizer {g} → ℂˣ)
    (hμ : ∀ g x y, μ g x * μ g y = stabilizerCocycle ω g x y * μ g (x * y)) :
    Nat.card (SimpleLabel ω r) = Nat.card G ^ 2 := by
  have hα (g : G) (x y : Subgroup.centralizer {g}) :
      stabilizerCocycle ω g x y = stabilizerCocycle ω g y x := by
    have h := hμ g y x
    rw [mul_comm (μ g y), hμ g x y, mul_comm y x] at h
    exact mul_right_cancel h
  have hG (g : G) : Nat.card (Subgroup.centralizer {g}) = Nat.card G := by
    rw [show Subgroup.centralizer {g} = ⊤ from eq_top_iff.2 fun x _ =>
      Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have h (c : ConjClasses G) : Nat.card (TensorCat.SimpleClass (TwistedFDRep.Obj.{0, 0, 0} ℂ
      (Subgroup.centralizer {r.1 c}) (stabilizerCocycle ω (r.1 c)))) = Nat.card G := by
    rw [← Nat.card_congr (lineEquiv mul_comm (hα _)), card_scalars _ (hμ _), hG]
  have hf (c : ConjClasses G) : Finite (TensorCat.SimpleClass (TwistedFDRep.Obj.{0, 0, 0} ℂ
      (Subgroup.centralizer {r.1 c}) (stabilizerCocycle ω (r.1 c)))) :=
    Nat.finite_of_card_ne_zero ((h c).trans_ne Nat.card_pos.ne')
  have := Fintype.ofFinite (ConjClasses G)
  rw [SimpleLabel, Nat.card_sigma, Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, sq,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr ConjClasses.mkEquiv]

/-- Value. The twisted double of a cyclic group of order `n` with a power of the standard 3-cocycle has
`n ^ 2` simple modules. -/
theorem card_simpleLabel_cyclic (n : ℕ) [NeZero n] (u : ℤ)
    (r : {r : ConjClasses (Multiplicative (ZMod n)) → Multiplicative (ZMod n) //
      ∀ c, ConjClasses.mk (r c) = c}) :
    Nat.card (SimpleLabel (fun t => (cyclicCocycle n ^ u).1 t.1 t.2.1 t.2.2) r) = n ^ 2 := by
  let ν (g x : Multiplicative (ZMod n)) : ℂˣ := Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I / n ^ 2 * (g.toAdd.val * x.toAdd.val)))
    (Complex.exp_ne_zero _)
  have hν (g x y : Multiplicative (ZMod n)) :
      ν g x * ν g y = (cyclicCocycle n).1 x y g * ν g (x * y) := by
    ext
    change Complex.exp _ * Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add, ← Complex.exp_add, toAdd_mul]
    congr 1
    ring
  have hκ (g x y : Multiplicative (ZMod n)) :
      (cyclicCocycle n).1 g x y = (cyclicCocycle n).1 x g y := by
    ext
    change Complex.exp _ = Complex.exp _
    congr 2
    rw [add_comm g.toAdd, add_comm (g.toAdd.val : ℂ)]
  rw [card_simpleLabel r (fun g x => ν g x ^ u) fun g x y => ?_, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]
  have h : stabilizerCocycle (fun t => (cyclicCocycle n ^ u).1 t.1 t.2.1 t.2.2) g x y =
      (cyclicCocycle n).1 x y g ^ u := by
    change (cyclicCocycle n).1 g x y ^ u * ((cyclicCocycle n).1 x g y ^ u)⁻¹ *
      (cyclicCocycle n).1 x y g ^ u = _
    rw [hκ, mul_inv_cancel, one_mul]
  rw [← mul_zpow, hν, mul_zpow, h]
  rfl

end Abelian

end SimpleLabelSanity

end Published.TwistedDouble
