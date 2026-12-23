/-
Tests for the bundled linear monoidal category `Vec_G^ω`.
-/
import Canon.TensorCat.TwistedGradedVect
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.FrameCocycle
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for `TensorCat.twistedGradedVect`

* The category is the matrix model `TensorCat.VecG k ω` with its structures
  (`carrier_eq_vecG`, `isTensorEquivalent_vecG`).
* The objects `δ_g`: their endomorphisms are the scalars, there is no nonzero morphism between
  two of them, every object is a finite direct sum of them, the unit object is `δ_1` and
  `δ_g ⊗ δ_h ≅ δ_{gh}` (`exists_simple_objects`); the classes of simple objects are the
  elements of the group (`rank_eq_card`).
* The morphisms from `δ_g` to `δ_h` form a vector space of dimension `1` when `g = h` and
  `0` otherwise (`finrank_δ_hom_δ`); the objects `δ_g` are pairwise non-isomorphic
  (`nonempty_δ_iso_iff`).
* The associativity constraint of `(δ_g ⊗ δ_h) ⊗ δ_m` is the scalar `ω g h m`
  (`associator_single`), and the unit constraints of `δ_g` are `(ω 1 1 g)⁻¹` and `ω g 1 1`
  (`leftUnitor_single`, `rightUnitor_single`).
* Cohomologous cocycles give tensor equivalent categories (`isTensorEquivalent_of_cohomologous`).
* For the trivial group the category is that of finite-dimensional vector spaces, and for no
  other group (`isTensorEquivalent_fgModuleCat_of_subsingleton`,
  `not_isTensorEquivalent_fgModuleCat`).
* The cocycle matters: on the group with two elements the category of the sign cocycle is not
  that of the trivial cocycle (`not_isTensorEquivalent_signCocycle_one`), and on the group
  with three elements the category of the carry cocycle is not that of its inverse
  (`not_isTensorEquivalent_carryCocycle_inv`).
-/

namespace TensorCat

namespace TwistedGradedVectSanity

open CategoryTheory MonoidalCategory groupCohomology

universe u v

section General

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The objects of the category are those of the matrix model `TensorCat.VecG k ω`. -/
theorem carrier_eq_vecG : (twistedGradedVect k ω).carrier = VecG k ω :=
  rfl

/-- The category is tensor equivalent to the matrix model `TensorCat.VecG k ω`. -/
theorem isTensorEquivalent_vecG :
    IsTensorEquivalent k (twistedGradedVect k ω).carrier (VecG k ω) :=
  IsTensorEquivalent.refl k (VecG k ω)

/-- The objects `δ_x`. There are objects `δ x`, one for each element of `G`, whose
endomorphisms are the scalars, without nonzero morphisms between those of distinct elements,
and of which every object is a finite direct sum; the unit object is `δ 1`, the product
`δ x ⊗ δ y` is isomorphic to `δ (x * y)`, and the object `δ x⁻¹` is dual to `δ x`. -/
theorem exists_simple_objects :
    ∃ δ : G → (twistedGradedVect k ω).carrier,
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : k, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ W : (twistedGradedVect k ω).carrier, ∃ (n : ℕ) (idx : Fin n → G)
        (ι : ∀ j, δ (idx j) ⟶ W) (π : ∀ j, W ⟶ δ (idx j)),
        (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
          ∑ j, π j ≫ ι j = 𝟙 W) ∧
      Nonempty (𝟙_ (twistedGradedVect k ω).carrier ≅ δ 1) ∧
      (∀ x y : G, Nonempty (δ x ⊗ δ y ≅ δ (x * y))) ∧
      ∀ x : G, Nonempty (ExactPairing (δ x) (δ x⁻¹)) :=
  VecG.exists_simple_objects k ω

/-- The object `δ_g` of the category: the one-dimensional space in degree `g`. -/
def δ (g : G) : (twistedGradedVect k ω).carrier :=
  VecG.single k ω g

/-- The linear structure on the objects `δ_g`: the vector space of morphisms from `δ_g` to
`δ_h` has dimension `1` when `g = h` and `0` otherwise. -/
theorem finrank_δ_hom_δ [DecidableEq G] (g h : G) :
    Module.finrank k (δ k ω g ⟶ δ k ω h) = if g = h then 1 else 0 :=
  VecG.finrank_single_hom_single g h

/-- The objects `δ_g` are pairwise non-isomorphic, and `δ_g ⊗ δ_h` is isomorphic to
`δ_{gh}`. -/
theorem nonempty_δ_iso_iff (g h : G) :
    (Nonempty (δ k ω g ≅ δ k ω h) ↔ g = h) ∧ Nonempty (δ k ω g ⊗ δ k ω h ≅ δ k ω (g * h)) :=
  ⟨VecG.single_iso_iff, VecG.nonempty_single_tensor_single_iso g h⟩

/-- The category has all finite direct sums of the objects `δ_g`, the empty sum included: for
every natural number `n` some simple object has an `n`-dimensional space of morphisms to
another object. -/
theorem exists_finrank_hom (n : ℕ) :
    ∃ V W : (twistedGradedVect k ω).carrier, Module.finrank k (V ⟶ V) = 1 ∧
      Module.finrank k (V ⟶ W) = n := by
  refine ⟨δ k ω 1, VecG.Obj.of k ω (Fin n) fun _ => 1, ?_, ?_⟩
  · classical simpa using finrank_δ_hom_δ k ω 1 1
  · let e : (VecG.single k ω 1 ⟶ VecG.Obj.of k ω (Fin n) fun _ => 1) ≃ₗ[k] (Fin n → k) :=
      { toFun := fun f j => VecG.mat f PUnit.unit j
        invFun := fun v => VecG.ofMat (Matrix.of fun _ j => v j) fun _ _ h => absurd rfl h
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq.trans (Module.finrank_fin_fun k)

/-- The category has as many classes of simple objects as `G` has elements. -/
theorem rank_eq_card : rank (twistedGradedVect k ω).carrier = Nat.card G :=
  VecG.rank_eq k ω

/-- The associativity constraint `(δ_g ⊗ δ_h) ⊗ δ_m ≅ δ_g ⊗ (δ_h ⊗ δ_m)` multiplies the basis
vector by the scalar `ω g h m`: this scalar is its one matrix entry. -/
theorem associator_single (g h m : G) :
    VecG.mat (MonoidalCategoryStruct.associator (C := (twistedGradedVect k ω).carrier)
        (VecG.single k ω g) (VecG.single k ω h) (VecG.single k ω m)).hom
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) =
      (ω.1 g h m : k) :=
  (VecG.mat_associator_hom (k := k) (ω := ω) _ _ _ _ _).trans rfl

/-- The left unit constraint `𝟙 ⊗ δ_g ≅ δ_g` is the scalar `(ω 1 1 g)⁻¹`. -/
theorem leftUnitor_single (g : G) :
    VecG.mat (MonoidalCategoryStruct.leftUnitor (C := (twistedGradedVect k ω).carrier)
        (VecG.single k ω g)).hom
      (PUnit.unit, PUnit.unit) PUnit.unit = (((ω.1 1 1 g)⁻¹ : kˣ) : k) :=
  (VecG.mat_leftUnitor_hom (k := k) (ω := ω) _ _ _).trans rfl

/-- The right unit constraint `δ_g ⊗ 𝟙 ≅ δ_g` is the scalar `ω g 1 1`. -/
theorem rightUnitor_single (g : G) :
    VecG.mat (MonoidalCategoryStruct.rightUnitor (C := (twistedGradedVect k ω).carrier)
        (VecG.single k ω g)).hom
      (PUnit.unit, PUnit.unit) PUnit.unit = (ω.1 g 1 1 : k) :=
  (VecG.mat_rightUnitor_hom (k := k) (ω := ω) _ _ _).trans rfl

/-- Cohomologous cocycles give tensor equivalent categories: if the 3-cocycles `ω` and `ω'`
differ by the coboundary of a 2-cochain `ψ`, the categories of `ω` and of `ω'` are tensor
equivalent. -/
theorem isTensorEquivalent_of_cohomologous {ω ω' : mulCocycles₃ G kˣ} (ψ : G → G → kˣ)
    (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c) :
    IsTensorEquivalent k (twistedGradedVect k ω).carrier (twistedGradedVect k ω').carrier :=
  VecG.isTensorEquivalent_of_cohomologous ψ h

/-- For the trivial group, the category is the category of finite-dimensional vector spaces
over `k`. -/
theorem isTensorEquivalent_fgModuleCat_of_subsingleton [Subsingleton G] :
    IsTensorEquivalent k (twistedGradedVect k ω).carrier (FGModuleCat.{u} k) :=
  VecG.isTensorEquivalent_fgModuleCat_of_subsingleton ω

/-- For a group with more than one element, the category is not the category of
finite-dimensional vector spaces over `k`. -/
theorem not_isTensorEquivalent_fgModuleCat [Nontrivial G] :
    ¬ IsTensorEquivalent k (twistedGradedVect k ω).carrier (FGModuleCat.{u} k) := fun h =>
  not_subsingleton G (VecG.subsingleton_of_isTensorEquivalent_fgModuleCat ω h)

end General

/-- The inverse of the sign cocycle on the group with two elements is the sign cocycle. -/
theorem ofCircle_signCocycle_inv :
    (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)⁻¹ =
      mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => ?_)
  refine inv_eq_of_mul_eq_one_left ?_
  rw [mulCocycles₃.ofCircle_apply, ← map_mul, signCocycle, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, map_one]

/-- The cocycle matters. On the group with two elements, the category of the sign cocycle,
whose value is `-1` at the triple of generators and `1` at every other triple, is not tensor
equivalent to the category of the trivial cocycle. -/
theorem not_isTensorEquivalent_signCocycle_one :
    ¬ IsTensorEquivalent ℂ
      (twistedGradedVect ℂ (mulCocycles₃.ofCircle signCocycle isMulCocycle₃_signCocycle)).carrier
      (twistedGradedVect ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)).carrier := by
  have h := VecG.not_isTensorEquivalent_signCocycle_inv
  have e : (mulCocycles₃.ofCircle (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) → Circle) isMulCocycle₃_one)⁻¹ = 1 := by
    rw [inv_eq_one]
    exact Subtype.ext (funext fun x => funext fun y => funext fun z => map_one Circle.toUnits)
  rwa [e, ofCircle_signCocycle_inv] at h

/-- The direction of the twist matters. On the group with three elements, the category of the
inverse of the carry cocycle is not tensor equivalent to the category of the carry cocycle. -/
theorem not_isTensorEquivalent_carryCocycle_inv :
    ¬ IsTensorEquivalent ℂ
      (twistedGradedVect ℂ
        (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)⁻¹).carrier
      (twistedGradedVect ℂ
        (mulCocycles₃.ofCircle carryCocycleB isMulCocycle₃_carryCocycle)).carrier :=
  VecG.not_isTensorEquivalent_carryCocycle_inv

end TwistedGradedVectSanity

end TensorCat
