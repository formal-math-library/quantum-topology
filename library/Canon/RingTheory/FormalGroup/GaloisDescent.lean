import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.FieldTheory.KrullTopology

noncomputable section

universe u v

namespace groupCohomology

variable (Γ : Type u) (A : Type v) [Group Γ] [TopologicalSpace Γ] [Group A] [TopologicalSpace A]
  [MulDistribMulAction Γ A]

/-- A 1-cocycle of `Γ` with values in the `Γ`-group `A`: a continuous map `z : Γ → A` with
`z(στ) = z(σ) · σ(z(τ))`. Continuity of the action is a hypothesis of theorems, not needed here.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), second definition.
Catalogue: ht-def-non-abelian-1-cocycle. -/
structure ContinuousCocycle₁ where
  /-- The map `z : Γ → A`. -/
  toFun : Γ → A
  /-- `z` is continuous. -/
  continuous_toFun : Continuous toFun
  /-- The cocycle relation `z(στ) = z(σ) · σ(z(τ))`. -/
  map_mul' : ∀ σ τ : Γ, toFun (σ * τ) = toFun σ * σ • toFun τ

namespace ContinuousCocycle₁

variable {Γ A}

/-- A cocycle is applied as the map `z : Γ → A`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), second definition.
Catalogue: ht-def-non-abelian-1-cocycle. -/
instance : CoeFun (ContinuousCocycle₁ Γ A) fun _ ↦ Γ → A := ⟨toFun⟩

/-- The zero cocycle `σ ↦ e_A`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), second definition.
Catalogue: ht-def-non-abelian-1-cocycle. -/
instance : One (ContinuousCocycle₁ Γ A) :=
  ⟨⟨fun _ ↦ 1, continuous_const, fun _ _ ↦ by simp only [smul_one, mul_one]⟩⟩

/-- `z` and `z'` are cohomologous: `z'(σ) = a⁻¹ · z(σ) · σ(a)` for some `a ∈ A` and all `σ`.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.1, prose.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 234, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered.
Original citation: Milne, Class Field Theory, Exercise A.
See more: Sahleh and Koshkoshi, First non-abelian cohomology of topological groups, arXiv:1412.7066,
Definition 2.2, Notice 2.3; Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, 18.3.1;
Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), third definition.
Catalogue: ht-def-non-abelian-galois-cohomology-set-h-1-a. -/
def Cohomologous (z z' : ContinuousCocycle₁ Γ A) : Prop :=
  ∃ a : A, ∀ σ : Γ, z' σ = a⁻¹ * z σ * σ • a

variable (Γ A) in
/-- Being cohomologous is an equivalence relation on cocycles.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.1, prose.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 234, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered.
Original citation: Milne, Class Field Theory, Exercise A.
See more: Sahleh and Koshkoshi, First non-abelian cohomology of topological groups, arXiv:1412.7066,
Definition 2.2, Notice 2.3; Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, 18.3.1;
Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), third definition.
Catalogue: ht-def-non-abelian-galois-cohomology-set-h-1-a. -/
def cohomologousSetoid : Setoid (ContinuousCocycle₁ Γ A) where
  r := Cohomologous
  iseqv := by
    refine ⟨fun z ↦ ⟨1, fun σ ↦ by simp only [inv_one, one_mul, smul_one, mul_one]⟩,
      fun {z z'} ⟨a, h⟩ ↦ ⟨a⁻¹, fun σ ↦ ?_⟩,
      fun {z z' z''} ⟨a, h⟩ ⟨b, h'⟩ ↦ ⟨a * b, fun σ ↦ ?_⟩⟩
    · rw [h σ, smul_inv']; group
    · rw [h' σ, h σ, smul_mul', mul_inv_rev]; group

end ContinuousCocycle₁

/-- The pointed set `H¹(Γ, A)`: continuous 1-cocycles modulo being cohomologous.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.1, prose.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 234, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered.
Original citation: Milne, Class Field Theory, Exercise A.
See more: Sahleh and Koshkoshi, First non-abelian cohomology of topological groups, arXiv:1412.7066,
Definition 2.2, Notice 2.3; Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, 18.3.1;
Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), third definition.
Catalogue: ht-def-non-abelian-galois-cohomology-set-h-1-a. -/
def ContinuousH1 : Type (max u v) := Quotient (ContinuousCocycle₁.cohomologousSetoid Γ A)

/-- The base point of `H¹(Γ, A)`, the class of the zero cocycle (the split classes).
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, §14.1, prose.
See more: Brinon–Conrad, CMI notes on p-adic Hodge theory, p. 234, prose.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered.
Original citation: Milne, Class Field Theory, Exercise A.
See more: Sahleh and Koshkoshi, First non-abelian cohomology of topological groups, arXiv:1412.7066,
Definition 2.2, Notice 2.3; Morris, Introduction to Arithmetic Groups, arXiv:math/0106063, 18.3.1;
Etingof, Lie groups and Lie algebras, arXiv:2201.09397.
See more: Hazewinkel, Formal Groups and Applications, (24.1.1), third definition.
Catalogue: ht-def-non-abelian-galois-cohomology-set-h-1-a. -/
instance : One (ContinuousH1 Γ A) := ⟨Quotient.mk _ 1⟩

end groupCohomology

namespace PowerSeries

variable (R : Type u) [CommRing R]

/-- A power series `a₁X + a₂X² + ⋯` without constant term: an element of the monoid whose
units form `𝔐`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
@[ext]
structure SubstMonoid where
  /-- The series `α(X)`. -/
  toPowerSeries : PowerSeries R
  /-- `α(0) = 0`. -/
  constantCoeff_eq_zero : toPowerSeries.constantCoeff = 0

/-- Series without constant term form a monoid under `α * β = α(β(X))`, with unit `X`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
instance : Monoid (SubstMonoid R) where
  mul f g := ⟨f.1.subst g.1, constantCoeff_subst_eq_zero g.2 _ f.2⟩
  one := ⟨X, constantCoeff_X⟩
  mul_assoc f g h := SubstMonoid.ext (subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' g.2) (HasSubst.of_constantCoeff_zero' h.2) f.1)
  one_mul f := SubstMonoid.ext (subst_X (HasSubst.of_constantCoeff_zero' f.2))
  mul_one f := SubstMonoid.ext (X_subst f.1)

/-- The group `𝔐` of power series `a₁X + a₂X² + ⋯` invertible under composition (over a field:
`a₁ ≠ 0`), the units of `SubstMonoid R`, with `α * β = α(β(X))`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
def SubstGroup : Type u := (SubstMonoid R)ˣ

/-- The group structure of `𝔐`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
instance : Group (SubstGroup R) := inferInstanceAs (Group (SubstMonoid R)ˣ)

variable {R} in
/-- The power series `α(X)` of `α ∈ 𝔐`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
def SubstGroup.toPowerSeries (α : SubstGroup R) : PowerSeries R :=
  (Units.val (α : (SubstMonoid R)ˣ)).toPowerSeries

/-- The topology of `𝔐` inherited from `R⟦X⟧` with `R` discrete: the coarsest making every
coefficient locally constant (for a field, the `X`-adic topology).
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
instance : TopologicalSpace (SubstGroup R) :=
  ⨅ n : ℕ, TopologicalSpace.induced (fun α : SubstGroup R ↦ coeff n α.toPowerSeries) ⊥

variable (G : Type v) [Monoid G] [MulSemiringAction G R]

/-- `G` (e.g. `Gal(K/k)`) acts on series through their coefficients, `α ↦ σ*α`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
instance : MulDistribMulAction G (SubstMonoid R) where
  smul σ f := ⟨map (MulSemiringAction.toRingHom G R σ) f.1, by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, f.2,
      map_zero]⟩
  one_smul f := SubstMonoid.ext (by ext n; exact one_smul G (coeff n f.1))
  mul_smul σ τ f := SubstMonoid.ext (by ext n; exact mul_smul σ τ (coeff n f.1))
  smul_mul σ f g := SubstMonoid.ext (map_subst (HasSubst.of_constantCoeff_zero' g.2) f.1)
  smul_one σ := SubstMonoid.ext (map_X _)

/-- The action `α ↦ σ*α` of `G` on `𝔐`, making `𝔐` a `Gal(K/k)`-group.
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
instance : MulDistribMulAction G (SubstGroup R) := Units.mulDistribMulActionRight

variable {R G}

/-- The filtration `𝔐ₙ = {α ∈ 𝔐 : α(X) ≡ X mod degree n + 1}` (`𝔐₀ = 𝔐`).
See more: Hazewinkel, Formal Groups and Applications, (24.1.8).
Catalogue: ht-con-the-group-of-invertible-power-series-under-composition-its-f. -/
def SubstGroup.filtration (n : ℕ) : Subgroup (SubstGroup R) :=
  have hs (f a : PowerSeries R) (ha : a.constantCoeff = 0) (hf : X ^ (n + 1) ∣ f) :
      X ^ (n + 1) ∣ f.subst a := by
    obtain ⟨g, rfl⟩ := hf
    rw [subst_mul (HasSubst.of_constantCoeff_zero' ha), subst_pow
      (HasSubst.of_constantCoeff_zero' ha), subst_X (HasSubst.of_constantCoeff_zero' ha)]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha) _) _
  have hX (f a : PowerSeries R) (ha : a.constantCoeff = 0) : (f - X).subst a = f.subst a - a := by
    rw [subst_sub (HasSubst.of_constantCoeff_zero' ha),
      subst_X (HasSubst.of_constantCoeff_zero' ha)]
  have hc (α : SubstGroup R) : α.toPowerSeries.constantCoeff = 0 :=
    (Units.val (α : (SubstMonoid R)ˣ)).2
  { carrier := {α | X ^ (n + 1) ∣ α.toPowerSeries - X}
    one_mem' := by
      change X ^ (n + 1) ∣ (X : PowerSeries R) - X
      rw [sub_self]; exact dvd_zero _
    mul_mem' := fun {α β} hα hβ ↦ by
      have h := dvd_add (hs _ β.toPowerSeries (hc β) hα) hβ
      rw [hX _ _ (hc β), sub_add_sub_cancel] at h
      exact h
    inv_mem' := fun {α} hα ↦ by
      have h := hs _ (α⁻¹).toPowerSeries (hc α⁻¹) hα
      have h1 : α.toPowerSeries.subst (α⁻¹).toPowerSeries = X :=
        congrArg SubstGroup.toPowerSeries (mul_inv_cancel α)
      rw [hX _ _ (hc α⁻¹), h1] at h
      exact dvd_sub_comm.mp h }

/-- The descent cocycle `σ ↦ α⁻¹ · σ*α = α⁻¹(σ*α(X))` of `α ∈ 𝔐`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def SubstGroup.descentCocycle (α : SubstGroup R) (σ : G) : SubstGroup R := α⁻¹ * σ • α

end PowerSeries

namespace FormalGroup

open CategoryTheory PowerSeries

variable {R : Type u} [CommRing R]

/-- `Aut_R(F) ≤ 𝔐`: the invertible series `α` with `α : F → F` and `α⁻¹ : F → F` homomorphisms.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def autGroup (F : FormalGroup R) : Subgroup (SubstGroup R) where
  carrier := {α | (∃ f : F.Hom F, f.toPowerSeries = α.toPowerSeries) ∧
    ∃ g : F.Hom F, g.toPowerSeries = α⁻¹.toPowerSeries}
  one_mem' := ⟨⟨Hom.id F, rfl⟩, ⟨Hom.id F, rfl⟩⟩
  mul_mem' := fun {α β} ⟨⟨f, hf⟩, ⟨f', hf'⟩⟩ ⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ ↦
    ⟨⟨g.comp f, by
      show f.toPowerSeries.subst g.toPowerSeries = α.toPowerSeries.subst β.toPowerSeries
      rw [hf, hg]⟩, ⟨f'.comp g', by
      rw [mul_inv_rev]
      show g'.toPowerSeries.subst f'.toPowerSeries = β⁻¹.toPowerSeries.subst α⁻¹.toPowerSeries
      rw [hf', hg']⟩⟩
  inv_mem' := fun {α} ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ ↦ ⟨⟨g, hg⟩, ⟨f, by rw [inv_inv]; exact hf⟩⟩

section Forms

variable {k : Type u} [CommRing k] (K : Type v) [CommRing K] [Algebra k K]

/-- `Aut_K(F) ≤ 𝔐` for a law `F` over `k`, a `Gal(K/k)`-stable subgroup.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def galoisAut (F : FormalGroup k) : Subgroup (SubstGroup K) := autGroup (F.map (algebraMap k K))

/-- `Gal(K/k)` acts on `Aut_K(F)` by `α ↦ σ*α`, since `σ*F = F`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
instance (F : FormalGroup k) : MulDistribMulAction (K ≃ₐ[k] K) (galoisAut K F) :=
  have key (σ : K ≃ₐ[k] K) (f : (F.map (algebraMap k K)).Hom (F.map (algebraMap k K))) :
      ∃ g : (F.map (algebraMap k K)).Hom (F.map (algebraMap k K)), g.toPowerSeries =
        PowerSeries.map (MulSemiringAction.toRingHom _ K σ) f.toPowerSeries := by
    set φ := MulSemiringAction.toRingHom (K ≃ₐ[k] K) K σ
    have hF : (F.map (algebraMap k K)).toPowerSeries.map φ =
        (F.map (algebraMap k K)).toPowerSeries := by
      ext n
      simp only [FormalGroup.map_toPowerSeries, MvPowerSeries.coeff_map]
      exact σ.commutes _
    have hm {τ : Type} (p : PowerSeries K) (a : MvPowerSeries τ K) (ha : a.constantCoeff = 0) :
        (p.subst a).map φ = (PowerSeries.map φ p).subst (a.map φ) :=
      map_subst (HasSubst.of_constantCoeff_zero ha) p
    have hmap := (hm _ _ (F.map (algebraMap k K)).zero_constantCoeff).symm.trans <|
      (congrArg (MvPowerSeries.map φ) f.map_add).trans <|
      (MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          f.constantCoeff_eq_zero) _).trans
      (congrArg (MvPowerSeries.subst · _) (funext fun i ↦ (hm _ _
        (MvPowerSeries.constantCoeff_X i)).trans
        (congrArg (PowerSeries.subst · _) (MvPowerSeries.map_X φ i))))
    rw [hF] at hmap
    exact ⟨⟨PowerSeries.map φ f.toPowerSeries, by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        f.constantCoeff_eq_zero, map_zero], hmap⟩, rfl⟩
  have mem (σ : K ≃ₐ[k] K) (α : SubstGroup K) (h : α ∈ galoisAut K F) :
      σ • α ∈ galoisAut K F := by
    obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := h
    obtain ⟨f', hf'⟩ := key σ f
    obtain ⟨g', hg'⟩ := key σ g
    refine ⟨⟨f', hf'.trans ?_⟩, ⟨g', hg'.trans ?_⟩⟩
    · rw [hf]; rfl
    · rw [← smul_inv', hg]; rfl
  { smul σ α := ⟨σ • α.1, mem σ α.1 α.2⟩
    one_smul α := Subtype.ext (one_smul _ α.1)
    mul_smul σ τ α := Subtype.ext (mul_smul σ τ α.1)
    smul_mul σ α β := Subtype.ext (smul_mul' σ α.1 β.1)
    smul_one σ := Subtype.ext (smul_one σ) }

/-- An isomorphism `e : F → G` of formal group laws as the element `e(X)` of `𝔐`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def Iso.toSubstGroup {F G : FormalGroup R} (e : Iso F G) : SubstGroup R :=
  ⟨⟨e.hom, e.constantCoeff_hom⟩, ⟨e.inv, e.constantCoeff_inv⟩, SubstMonoid.ext e.hom_subst_inv,
    SubstMonoid.ext e.inv_subst_hom⟩

/-- `Ψ` is an `L/k`-form of `Φ` (a twisted form): `Φ` and `Ψ` become isomorphic over `L`.
See more: Hazewinkel, Formal Groups and Applications, (18.5.3).
Catalogue: ht-def-twisted-form-galois-descent-form. -/
def FGL.IsForm (Φ Ψ : FGL k) : Prop :=
  IsIsomorphic ((FGL.baseChange (algebraMap k K)).obj Φ) ((FGL.baseChange (algebraMap k K)).obj Ψ)

/-- `Iso_{K/k}(F)`: the `K/k`-forms of `F` up to isomorphism over `k`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.10).
Catalogue: ht-def-twisted-form-galois-descent. -/
def FGL.Forms (F : FGL k) : Type u :=
  Quotient ((isIsomorphicSetoid (FGL k)).comap
    (Subtype.val : {G : FGL k // F.IsForm K G} → FGL k))

end Forms

variable {k : Type u} [Field k] (K : Type v) [Field K] [Algebra k K]

/-- The graph of the classifying map `Iso_{K/k}(F) → H¹(Gal(K/k), Aut_K(F))`: `[G] ↦ [z]` when
`z(σ) = α⁻¹ · σ*α` for some isomorphism `α : F → G` over `K`.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def FGL.ClassifyingRel (F : FGL k) (c : F.Forms K)
    (h : groupCohomology.ContinuousH1 (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup)) : Prop :=
  ∃ (G : {G : FGL k // F.IsForm K G})
    (e : Iso (F.toFormalGroup.map (algebraMap k K)) (G.1.toFormalGroup.map (algebraMap k K)))
    (z : groupCohomology.ContinuousCocycle₁ (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup)),
    Quotient.mk _ G = c ∧ Quotient.mk _ z = h ∧
      ∀ σ, (z σ : SubstGroup K) = e.toSubstGroup.descentCocycle σ

open scoped Pointwise in
/-- The classifying map `Iso_{K/k}(F) → H¹(Gal(K/k), Aut_K(F))`, `[G] ↦ [σ ↦ α⁻¹ · σ*α]` for an
isomorphism `α : F → G` over `K` (chosen; the class depends neither on `α` nor on `G` within its
class over `k`). `K/k` is algebraic, so that the cocycle is continuous for the Krull topology.
See more: Hazewinkel, Formal Groups and Applications, (24.1.11).
Catalogue: ht-con-galois-descent-classification-of-twisted-forms-by-h-1-of-the. -/
def FGL.classifyingMap (F : FGL k) [Algebra.IsAlgebraic k K] :
    F.Forms K → groupCohomology.ContinuousH1 (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup) :=
  have hsymm {A B : FormalGroup K} (e : Iso A B) : e.symm.toSubstGroup = e.toSubstGroup⁻¹ :=
    Units.ext rfl
  have htrans {A B C : FormalGroup K} (e₁ : Iso A B) (e₂ : Iso B C) :
      (e₁.trans e₂).toSubstGroup = e₂.toSubstGroup * e₁.toSubstGroup := Units.ext rfl
  have fix (σ : K ≃ₐ[k] K) (G : FormalGroup k) : (G.map (algebraMap k K)).map
      (MulSemiringAction.toRingHom _ K σ) = G.map (algebraMap k K) := by
    ext1
    simp only [FormalGroup.map_toPowerSeries]
    ext n
    simp only [MvPowerSeries.coeff_map]
    exact σ.commutes _
  have tr {A A' B B' : FormalGroup K} (hA : A = A') (hB : B = B') (e : Iso A B) :
      ∃ e' : Iso A' B', e'.hom = e.hom ∧ e'.inv = e.inv := by
    subst hA hB; exact ⟨e, rfl, rfl⟩
  have conj (σ : K ≃ₐ[k] K) (G H : FGL k)
      (e : Iso (G.toFormalGroup.map (algebraMap k K)) (H.toFormalGroup.map (algebraMap k K))) :
      ∃ e' : Iso (G.toFormalGroup.map (algebraMap k K)) (H.toFormalGroup.map (algebraMap k K)),
        e'.toSubstGroup = σ • e.toSubstGroup := by
    obtain ⟨e', h, -⟩ := tr (fix σ G.toFormalGroup) (fix σ H.toFormalGroup)
      ((FGL.baseChange (MulSemiringAction.toRingHom _ K σ)).map
        (X := (FGL.baseChange (algebraMap k K)).obj G)
        (Y := (FGL.baseChange (algebraMap k K)).obj H) e)
    exact ⟨e', Units.ext (SubstMonoid.ext h)⟩
  have mem (e : Iso (F.toFormalGroup.map (algebraMap k K)) (F.toFormalGroup.map (algebraMap k K))) :
      e.toSubstGroup ∈ galoisAut K F.toFormalGroup :=
    ⟨⟨⟨e.hom, e.constantCoeff_hom, e.map_hom⟩, rfl⟩, ⟨⟨e.inv, e.constantCoeff_inv, e.map_inv⟩, rfl⟩⟩
  have desc (G : FGL k)
      (e : Iso (F.toFormalGroup.map (algebraMap k K)) (G.toFormalGroup.map (algebraMap k K)))
      (σ : K ≃ₐ[k] K) : e.toSubstGroup.descentCocycle σ ∈ galoisAut K F.toFormalGroup := by
    obtain ⟨e', he'⟩ := conj σ F G e
    show e.toSubstGroup⁻¹ * σ • e.toSubstGroup ∈ _
    rw [← he', ← hsymm, ← htrans]
    exact mem _
  have hcoeff (f g g' : PowerSeries K) (hg : g.constantCoeff = 0) (hg' : g'.constantCoeff = 0)
      (n : ℕ) (h : ∀ i ≤ n, coeff i g = coeff i g') :
      coeff n (f.subst g) = coeff n (f.subst g') := by
    have ht : trunc (n + 1) g = trunc (n + 1) g' := by
      ext i
      simp only [coeff_trunc]
      split_ifs with hi
      exacts [h i (Nat.lt_succ_iff.mp hi), rfl]
    have hp (d : ℕ) : coeff n (g ^ d) = coeff n (g' ^ d) := by
      have h' : trunc (n + 1) (g ^ d) = trunc (n + 1) (g' ^ d) := by
        rw [← trunc_trunc_pow g, ht, trunc_trunc_pow]
      have := congrArg (Polynomial.coeff · n) h'
      simpa only [coeff_trunc, Nat.lt_succ_self, if_true] using this
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
      coeff_subst' (HasSubst.of_constantCoeff_zero' hg')]
    simp only [hp]
  have cont (G : FGL k)
      (e : Iso (F.toFormalGroup.map (algebraMap k K)) (G.toFormalGroup.map (algebraMap k K))) :
      Continuous fun σ : K ≃ₐ[k] K ↦
        (⟨e.toSubstGroup.descentCocycle σ, desc G e σ⟩ : galoisAut K F.toFormalGroup) := by
    refine continuous_induced_rng.2 (continuous_iInf_rng.2 fun n ↦ continuous_induced_rng.2 ?_)
    refine @continuous_def _ _ _ ⊥ _ |>.2 fun U _ ↦ isOpen_iff_forall_mem_open.2 fun σ₀ hσ₀ ↦ ?_
    let S : Set K := (fun i ↦ coeff i e.toSubstGroup.toPowerSeries) '' Set.Iic n
    have : Finite S := ((Set.finite_Iic n).image _).to_subtype
    have : FiniteDimensional k (IntermediateField.adjoin k S) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    refine ⟨σ₀ • ((IntermediateField.adjoin k S).fixingSubgroup : Set (K ≃ₐ[k] K)), ?_,
      (IntermediateField.fixingSubgroup_isOpen _).smul σ₀, ⟨1, one_mem _, mul_one σ₀⟩⟩
    rintro _ ⟨h, hh, rfl⟩
    have hσ : coeff n ((e.toSubstGroup⁻¹ * (σ₀ * h) • e.toSubstGroup).toPowerSeries) =
        coeff n ((e.toSubstGroup⁻¹ * σ₀ • e.toSubstGroup).toPowerSeries) := by
      refine hcoeff _ _ _ ((Units.val ((σ₀ * h) • e.toSubstGroup : (SubstMonoid K)ˣ)).2)
        ((Units.val (σ₀ • e.toSubstGroup : (SubstMonoid K)ˣ)).2) n fun i hi ↦ ?_
      show coeff i (PowerSeries.map _ e.hom) = coeff i (PowerSeries.map _ e.hom)
      rw [coeff_map, coeff_map, MulSemiringAction.toRingHom_apply,
        MulSemiringAction.toRingHom_apply, mul_smul]
      exact congrArg (σ₀ • ·) ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hh _
        (IntermediateField.subset_adjoin k S ⟨i, hi, rfl⟩))
    exact (congrArg (· ∈ U) hσ).mpr hσ₀
  let cocycle (G : FGL k)
      (e : Iso (F.toFormalGroup.map (algebraMap k K)) (G.toFormalGroup.map (algebraMap k K))) :
      groupCohomology.ContinuousCocycle₁ (K ≃ₐ[k] K) (galoisAut K F.toFormalGroup) :=
    { toFun σ := ⟨e.toSubstGroup.descentCocycle σ, desc G e σ⟩
      continuous_toFun := cont G e
      map_mul' σ τ := Subtype.ext <| by
        show e.toSubstGroup.descentCocycle (σ * τ) =
          e.toSubstGroup.descentCocycle σ * σ • e.toSubstGroup.descentCocycle τ
        simp only [SubstGroup.descentCocycle, smul_mul', smul_inv', mul_smul]
        group }
  have indep (G H : FGL k) (φ : G ≅ H)
      (e : Iso (F.toFormalGroup.map (algebraMap k K)) (G.toFormalGroup.map (algebraMap k K)))
      (e' : Iso (F.toFormalGroup.map (algebraMap k K)) (H.toFormalGroup.map (algebraMap k K))) :
      (Quotient.mk _ (cocycle G e) : groupCohomology.ContinuousH1 _ _) =
        Quotient.mk _ (cocycle H e') := by
    let ψ : Iso (G.toFormalGroup.map (algebraMap k K)) (H.toFormalGroup.map (algebraMap k K)) :=
      (FGL.baseChange (algebraMap k K)).map φ.hom
    have hψ (σ : K ≃ₐ[k] K) : σ • ψ.toSubstGroup = ψ.toSubstGroup := by
      refine Units.ext (SubstMonoid.ext ?_)
      show PowerSeries.map _ (PowerSeries.map _ _) = PowerSeries.map _ _
      ext n
      simp only [coeff_map]
      exact σ.commutes _
    let a := (e'.trans ψ.symm).trans e.symm
    refine Quotient.sound ⟨⟨a.toSubstGroup, mem a⟩, fun σ ↦ Subtype.ext ?_⟩
    show e'.toSubstGroup.descentCocycle σ =
      a.toSubstGroup⁻¹ * e.toSubstGroup.descentCocycle σ * σ • a.toSubstGroup
    simp only [a, htrans, hsymm, SubstGroup.descentCocycle, smul_mul', smul_inv', hψ]
    group
  Quotient.lift (fun G ↦ Quotient.mk _ (cocycle G.1 (Classical.choice G.2).hom))
    fun G H ⟨φ⟩ ↦ indep G.1 H.1 φ _ _

end FormalGroup
