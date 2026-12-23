/-
The Johnson homomorphism of a surface read in a marking of its fundamental group.
-/
import Canon.Bridge.Proofs.Surface.BorderedIntersectionForm
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Johnson.Tau
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.JohnsonHomomorphism

/-!
# The Johnson homomorphism in a marking

In a marking of the fundamental group in which the boundary circle is the surface word, the
Torelli group maps to the word Torelli group, and a Johnson homomorphism of the surface is the
Johnson homomorphism of the word Torelli group followed by an isomorphism of the exterior cubes.

## Main definitions and results

* `StableMappingClass.Johnson.markedHomology`: exponent vectors to homology classes.
* `StableMappingClass.Johnson.markedTorelli`: the map of Torelli groups.
* `StableMappingClass.Johnson.exists_linearEquiv_tau`: the comparison.
* `StableMappingClass.Johnson.ker_eq_comap_ker_tau`: the kernels agree.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology
open Surface (surfaceRelator torelliGroup IsJohnsonHomomorphism IsJohnsonValue)
open Surface.Johnson (Homology wordStabilizer form expo)

noncomputable section

namespace StableMappingClass.Johnson

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- The first homology of a space. -/
abbrev firstHomologyGroup (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)

/-- The homology class of a based loop. -/
abbrev loopHomologyClass {X : Type} [TopologicalSpace X] (x : X) :
    Additive (FundamentalGroup X x) →+ firstHomologyGroup X :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x

/-- The map from exponent vectors to homology classes given by a marking. -/
def markedHomology (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) :
    Homology g →ₗ[ℤ] firstHomologyGroup S :=
  Finsupp.linearCombination ℤ fun x =>
    loopHomologyClass x₀ (Additive.ofMul (μ.symm (FreeGroup.of x)))

variable (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class of a loop is the image of its exponent vector. -/
theorem markedHomology_expo (a : FundamentalGroup S x₀) :
    markedHomology μ (expo (μ a)) = loopHomologyClass x₀ (Additive.ofMul a) := by
  obtain ⟨f, rfl⟩ := μ.symm.surjective a
  rw [μ.apply_symm_apply]
  induction f using FreeGroup.induction_on with
  | C1 => rw [Surface.Johnson.expo_one, map_zero, map_one, ofMul_one, map_zero]
  | of x =>
    rw [Surface.Johnson.expo_of, markedHomology, Finsupp.linearCombination_single]
    exact @one_smul ℤ _ _ (firstHomologyGroup S).isModule.toMulAction _
  | inv_of x hx => rw [Surface.Johnson.expo_inv, map_neg, hx, map_inv, ofMul_inv, map_neg]
  | mul a b ha hb =>
    rw [Surface.Johnson.expo_mul, map_add, ha, hb, map_mul, ofMul_mul, map_add]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A marking identifies exponent vectors with homology classes. -/
theorem markedHomology_bijective [PathConnectedSpace S] :
    Function.Bijective (markedHomology μ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨f, rfl⟩ := exists_expo_eq a
    have h : loopHomologyClass x₀ (Additive.ofMul (μ.symm f)) = 0 := by
      rw [← markedHomology_expo μ, μ.apply_symm_apply, ha]
    rw [Hurewicz.loopClass_eq_zero_iff] at h
    have h' : f ∈ commutator (FreeGroup (Fin g ⊕ Fin g)) := by
      have hm := Subgroup.mem_map_of_mem μ.toMonoidHom h
      rw [_root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ μ.surjective, ← _root_.commutator_def] at hm
      simpa using hm
    exact congrArg Multiplicative.toAdd
      (Abelianization.commutator_subset_ker (FreeGroup.exponentVector (Fin g ⊕ Fin g)) h')
  · obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ b
    exact ⟨expo (μ a.toMul), markedHomology_expo μ a.toMul⟩

variable (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)

/-- The action on homology of a diffeomorphism is the action of its marked class on exponent
vectors. -/
theorem diffeoAction_markedHomology (f : Surface.diffeoGroup o (∅ : Set S)) (v : Homology g) :
    (Surface.torelliGroup.diffeoAction o f).hom.hom (markedHomology μ v) =
      markedHomology μ (homAction g (markedAction hx₀ μ (QuotientGroup.mk f)) v) := by
  obtain ⟨w, rfl⟩ := exists_expo_eq v
  obtain ⟨a, rfl⟩ := μ.surjective w
  rw [homAction_expo, markedAction_mk_apply, markedHomology_expo, markedHomology_expo]
  suffices key : ∀ (u : C(S, S)) {y : S} (hy : u x₀ = y),
      loopHomologyClass y (Additive.ofMul (FundamentalGroup.mapOfEq u hy a)) =
        (Surface.torelliGroup.homology.map (TopCat.ofHom u)).hom
          (loopHomologyClass x₀ (Additive.ofMul a)) from
    (key _ (f.2.1.2 x₀ hx₀)).symm
  intro u y hy
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul a)).symm

variable {μ} in
/-- A mapping class is in the Torelli group exactly when its marked action is in the word Torelli
group. -/
theorem mem_torelliGroup_iff [PathConnectedSpace S]
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ torelliGroup o ↔ markedAction hx₀ μ φ ∈ wordTorelli g := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have hbij := markedHomology_bijective μ
  change Surface.torelliGroup.diffeoAction o f = 1 ↔
    _ ∧ homAction g (markedAction hx₀ μ (QuotientGroup.mk f)) = 1
  refine ⟨fun h => ⟨hz _, LinearEquiv.ext fun v => hbij.1 ?_⟩, fun h => ?_⟩
  · rw [← diffeoAction_markedHomology μ hx₀ f v, h]
    rfl
  · ext : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
    obtain ⟨v, rfl⟩ := hbij.2 b
    rw [diffeoAction_markedHomology μ hx₀ f v, h.2]
    rfl

variable {μ} in
/-- The map of the Torelli group to the word Torelli group given by a marking. -/
def markedTorelli [PathConnectedSpace S]
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g) :
    torelliGroup o →* wordTorelli g :=
  ((markedAction hx₀ μ).comp (torelliGroup o).subtype).codRestrict _
    fun φ => (mem_torelliGroup_iff hx₀ hz φ).1 φ.2

variable {μ} in
/-- When the marked action is injective with image the stabiliser, the Torelli groups are
isomorphic. -/
theorem markedTorelli_bijective [PathConnectedSpace S]
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinj : Function.Injective (markedAction (o := o) hx₀ μ))
    (hrange : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range) :
    Function.Bijective (markedTorelli hx₀ hz) := by
  refine ⟨fun φ ψ h => Subtype.ext (hinj (congrArg Subtype.val h)), fun α => ?_⟩
  obtain ⟨φ, hφ⟩ := hrange α.2.1
  exact ⟨⟨φ, (mem_torelliGroup_iff hx₀ hz φ).2 (hφ ▸ α.2)⟩, Subtype.ext hφ⟩

/-- The isomorphism of exterior powers induced by an isomorphism. -/
def exteriorPowerEquiv {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (n : ℕ) (e : A ≃ₗ[R] B) :
    ⋀[R]^n A ≃ₗ[R] ⋀[R]^n B :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
      simp [Function.comp_def]))
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
      simp [Function.comp_def]))

variable {μ}

/-- The value of a diffeomorphism on the loops, multiplied as paths, is its value in the marking,
the classes being negated. -/
theorem isJohnsonValue_marked_iff (f : Surface.diffeoGroup o (∅ : Set S))
    (Q : LinearMap.BilinForm ℤ (firstHomologyGroup S)) (t : ⋀[ℤ]^3 (firstHomologyGroup S)) :
    IsJohnsonValue (fun a => (-markedHomology μ) (expo a)) Q
        (markedAction (o := o) hx₀ μ (QuotientGroup.mk f)) t ↔
      IsJohnsonValue
        (fun x : (FundamentalGroup S x₀)ᵐᵒᵖ => loopHomologyClass x₀ (Additive.ofMul x.unop)) Q
        (fun x => MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
          (f.2.1.2 x₀ hx₀) x.unop)) t := by
  refine Surface.isJohnsonValue_iff_of_mulEquiv
    (μ.symm.trans (MulEquiv.inv' (FundamentalGroup S x₀))) (fun a => ?_) fun a => ?_
  · obtain ⟨p, rfl⟩ := μ.surjective a
    rw [LinearMap.neg_apply, markedHomology_expo, ← map_neg, ← ofMul_inv]
    simp
  · obtain ⟨p, rfl⟩ := μ.surjective a
    rw [markedAction_mk_apply]
    simp [map_inv]

variable [T2Space S]

/-- In a marking of the boundary word every intersection form is a sign times the standard form
of the negated classes. -/
theorem exists_sign_form (hS : Surface.IsOfType S g 1 0) (c : C(Circle, S)) (hc : c 1 = x₀)
    (hci : Function.Injective c) (hrange : Set.range c = (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop c).cast hc.symm hc.symm))) = surfaceRelator g) :
    ∃ k : ℤ, k * k = 1 ∧ ∀ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q →
      ∀ a b, Q ((-markedHomology μ) a) ((-markedHomology μ) b) = k * form a b := by
  classical
  obtain ⟨Q₀, -, huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hci hrange hc μ hμ
  refine ⟨-k, by rwa [neg_mul_neg], fun Q hQ => ?_⟩
  rw [huniq Q hQ]
  suffices h : Q₀.compl₁₂ (-markedHomology μ) (-markedHomology μ) = (-k) • form from
    fun a b => LinearMap.congr_fun₂ h a b
  refine LinearMap.ext_basis Finsupp.basisSingleOne Finsupp.basisSingleOne fun x y => ?_
  simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, form_basis, smul_eq_mul]
  rw [show -k * (-1 * Surface.symplecticSum (Pi.single x 1) (Pi.single y 1)) =
    k * Surface.symplecticSum (Pi.single x 1) (Pi.single y 1) by ring, ← hQv x y]
  simp [markedHomology]

/-- **Comparison.** A Johnson homomorphism of the surface is the homomorphism `tau` of the marked
classes followed by an isomorphism of the exterior cubes. -/
theorem exists_linearEquiv_tau [PathConnectedSpace S] (hS : Surface.IsOfType S g 1 0)
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Function.Injective c)
    (hrange : Set.range c = (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop c).cast hc.symm hc.symm))) = surfaceRelator g)
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    {τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomologyGroup S))}
    (hτ : IsJohnsonHomomorphism o x₀ hx₀ τ) :
    ∃ Ψ : ⋀[ℤ]^3 (Homology g) ≃ₗ[ℤ] ⋀[ℤ]^3 (firstHomologyGroup S),
      ∀ φ, τ φ = Multiplicative.ofAdd (Ψ (tau g (markedTorelli hx₀ hz φ)).toAdd) := by
  classical
  obtain ⟨k, hk, hform⟩ := exists_sign_form (o := o) hS c hc hci hrange hμ
  obtain ⟨Q, hQ, hτ⟩ := hτ
  have hbij : Function.Bijective (-markedHomology μ) :=
    (Equiv.neg (firstHomologyGroup S)).bijective.comp (markedHomology_bijective μ)
  let Le := LinearEquiv.ofBijective (-markedHomology μ) hbij
  let K : ⋀[ℤ]^3 (Homology g) ≃ₗ[ℤ] ⋀[ℤ]^3 (Homology g) :=
    LinearEquiv.smulOfUnit ⟨k, k, hk, hk⟩
  refine ⟨K.trans (exteriorPowerEquiv 3 Le), fun φ => ?_⟩
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  have h₁ := (isJohnsonValue_marked_iff (μ := μ) hx₀ f Q _).2 (hτ φ f hf)
  rw [hf] at h₁
  have h₂ := isJohnsonValue_map (Q' := Q) (-markedHomology μ) hk (hform Q hQ)
    (isJohnsonValue_tau (markedTorelli hx₀ hz φ))
  have heq := Surface.IsJohnsonValue.eq
    (hF := (AddMonoidHom.toMultiplicative (-markedHomology μ).toAddMonoidHom).comp
      (FreeGroup.exponentVector (Fin g ⊕ Fin g)))
    ((Finsupp.basisSingleOne (R := ℤ) (ι := Fin g ⊕ Fin g)).map Le)
    (fun x => by simp [Le, FreeGroup.exponentVector]) (k := -k) (by rwa [neg_mul_neg])
    (fun x y => by
      rw [Module.Basis.map_apply, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
        LinearEquiv.ofBijective_apply, hform Q hQ, form_basis]
      ring) h₁ h₂
  refine Multiplicative.toAdd.injective (heq.trans ?_)
  exact (LinearMap.map_smul (exteriorPower.map 3 (-markedHomology μ)) k _).symm

/-- **The kernels agree.** -/
theorem ker_eq_comap_ker_tau [PathConnectedSpace S] (hS : Surface.IsOfType S g 1 0)
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Function.Injective c)
    (hrange : Set.range c = (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop c).cast hc.symm hc.symm))) = surfaceRelator g)
    (hz : ∀ φ : Surface.Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    {τ : torelliGroup o →* Multiplicative (⋀[ℤ]^3 (firstHomologyGroup S))}
    (hτ : IsJohnsonHomomorphism o x₀ hx₀ τ) :
    τ.ker = (tau g).ker.comap (markedTorelli hx₀ hz) := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_tau hx₀ hS c hc hci hrange hμ hz hτ
  ext φ
  rw [MonoidHom.mem_ker, hΨ, Subgroup.mem_comap, MonoidHom.mem_ker, ← toAdd_eq_zero,
    toAdd_ofAdd, LinearEquiv.map_eq_zero_iff, toAdd_eq_zero]

end StableMappingClass.Johnson
