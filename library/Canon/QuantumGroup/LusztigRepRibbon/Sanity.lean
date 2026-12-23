/-
Tests for the ribbon structure of `Rep_q^fd(G)` over its ring of definition.
-/
import Canon.QuantumGroup.LusztigRepRibbon
import Canon.QuantumGroup.LusztigRepBraiding.Sanity
import Canon.Lemmas.QuantumGroup.LusztigRep.PairingSl2

/-!
# Tests for the ribbon structure of `Rep_q^fd(G)` over `ℤ[q^(1/d), q^(-1/d)]`

`QuantumGroup.RibbonDatum.laurentRibbon D hD` is the ribbon category `Rep_q^fd(G)` over the ring
`ℤ[T, T⁻¹]` of Laurent polynomials, for data `D` whose root of `q` is the variable `T`.

* The category: its objects are the objects of `Rep_q(G)` that are free of finite rank; the
  characters of rank one, among them the trivial object, are objects; the objects have no
  torsion, so that the module `ℤ[T, T⁻¹] / (2)` with the trivial action, which is finitely
  generated, is not one; the morphisms, the tensor product, the unit and the duals are those of
  `Rep_q(G)`.
* Values: the braiding exchanges `v ⊗ w` into `q^B (x, y) • w ⊗ v` for a highest weight vector
  `v` of degree `x` and a vector `w` of degree `y`; the twist multiplies such a `v` by
  `(-1) ^ φ(x) * q^B (x, x + 2ρ)`; the twist is a ribbon structure of the braiding.
* Uniqueness: a braiding with these values is the braiding of the ribbon category, and a
  ribbon structure with these values is its twist.
* The constructions: the braiding is the restriction of the R-matrix braiding of the generic
  fibres (`FreeLusztigRep.braidedCategory`), the twist is the one of the pivotal structure of `φ`
  and of the Drinfeld morphism (`FreeLusztigRep.twist`).
* The braiding and the twist are Lusztig's, and those of every braided monoidal and ribbon
  structure of the data (`QuantumGroup.LusztigRibbonData D`) on these objects.
* `SL₂`: on the tensor square of the vector representation the braiding is the R-matrix of
  Example 1.19 of the source followed by the exchange of the factors; for `d = 2`, `q = T ^ 2`
  it multiplies `v₊ ⊗ v₊` by `T` and the twist multiplies the vector representation by
  `± T ^ 3`.  The braiding is not its reverse, and the twist is neither its inverse nor the
  identity.
* `SL₂`: the vector representation is not transparent, `c_(V,V) ∘ c_(V,V) ≠ id`, so that it
  does not lie in the Müger centre.
* `SL₂` against the Temperley–Lieb category of the source, `q = A ^ 2`: the braiding multiplies
  the invariant vector of the tensor square of the vector representation, and every invariant
  pairing `ev : V ⊗ V ⟶ 𝟙`, by `-q ^ (-3/2)`, the eigenvalue `-A⁻³` of
  `A • 1 + A⁻¹ • (cup ∘ cap)`; the inverse of the twist is `-q ^ (-3/2)` for the nonzero `φ`,
  the ribbon element `-A⁻³` on `[1]`; and `ev = ev ∘ (θ ⊗ id) ∘ σ` holds exactly for the
  nonzero `φ`.
* A torus: the braiding is the exchange of the factors multiplied by `q^B`.
* Footnote 3 of the source: for a semisimple group the form `B` is determined by `d`, and `d`
  by `q = T ^ d`, so that the ribbon category depends on the data only through `φ`; for
  `SL₂` the integer `d` is a multiple of the determinant `2` of the Cartan matrix and
  `B(x, y) = x y / 2`.
-/

namespace QuantumGroup

namespace RibbonDatum

universe u

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum RestrictedUq LaurentPolynomial

section Category

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- The objects of the ribbon category are the objects of `Rep_q(G)` over `ℤ[T, T⁻¹]` that are
free of finite rank, with the morphisms of `Rep_q(G)`. -/
theorem laurentRibbon_obj : (D.laurentRibbon hD).Obj = FreeLusztigRep G ℤ[T;T⁻¹] q :=
  rfl

/-- An object of `Rep_q(G)` is an object of the ribbon category exactly when its underlying
module is free of finite rank. -/
theorem exists_laurentRibbon_obj_eq_iff (V : LusztigRep G ℤ[T;T⁻¹] q) :
    (∃ X : (D.laurentRibbon hD).Obj, X.obj = V) ↔
      Module.Finite ℤ[T;T⁻¹] V.V ∧ Module.Free ℤ[T;T⁻¹] V.V :=
  ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨V, h⟩, rfl⟩⟩

/-- The objects of rank one of the characters of `G`, among them the trivial object, are
objects of the ribbon category. -/
theorem exists_laurentRibbon_obj_eq_ofCharacter {x : Λ} (hx : ∀ i, G.coroot i x = 0) :
    ∃ X : (D.laurentRibbon hD).Obj,
      X.obj = LusztigRep.ofCharacter G ℤ[T;T⁻¹] q hx ℤ[T;T⁻¹] :=
  ⟨⟨LusztigRep.ofCharacter G ℤ[T;T⁻¹] q hx ℤ[T;T⁻¹],
    inferInstanceAs (Module.Finite ℤ[T;T⁻¹] ℤ[T;T⁻¹]),
    inferInstanceAs (Module.Free ℤ[T;T⁻¹] ℤ[T;T⁻¹])⟩, rfl⟩

/-- The objects of the ribbon category have no torsion. -/
theorem laurentRibbon_obj_eq_zero_of_smul_eq_zero (X : (D.laurentRibbon hD).Obj)
    {c : ℤ[T;T⁻¹]} {v : X.obj.V} (hc : c ≠ 0) (h : c • v = 0) : v = 0 := by
  have hfree : Module.Free ℤ[T;T⁻¹] X.obj.V := X.property.2
  have hreg : IsSMulRegular X.obj.V c :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hc)
  exact hreg (h.trans (smul_zero c).symm)

/-- **A finitely generated object that is not an object of the ribbon category**: the module
`ℤ[T, T⁻¹] / (2)` with the trivial action of the quantum group is finitely generated, and it is
not free: twice each of its elements is zero. -/
theorem finite_and_not_exists_laurentRibbon_obj_eq_ofCharacter_quotient :
    Module.Finite ℤ[T;T⁻¹] (ℤ[T;T⁻¹] ⧸ Ideal.span {(2 : ℤ[T;T⁻¹])}) ∧
      ¬ ∃ X : (D.laurentRibbon hD).Obj,
        X.obj = LusztigRep.ofCharacter G ℤ[T;T⁻¹] q (x := 0) (fun _ => map_zero _)
          (ℤ[T;T⁻¹] ⧸ Ideal.span {(2 : ℤ[T;T⁻¹])}) := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨⟨V, hV1, hV2⟩, hV⟩
  change V = _ at hV
  subst hV
  have hfree : Module.Free ℤ[T;T⁻¹] (ℤ[T;T⁻¹] ⧸ Ideal.span {(2 : ℤ[T;T⁻¹])}) := hV2
  have h2 : (2 : ℤ[T;T⁻¹]) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ[T;T⁻¹])}) 1 = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (a := (2 : ℤ[T;T⁻¹]) * 1)).mpr
      (by rw [mul_one]; exact Ideal.subset_span rfl)
  have hreg : IsSMulRegular (ℤ[T;T⁻¹] ⧸ Ideal.span {(2 : ℤ[T;T⁻¹])}) (2 : ℤ[T;T⁻¹]) :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero laurentPolynomial_two_ne_zero)
  have h1 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ[T;T⁻¹])}) 1 = 0 :=
    hreg (h2.trans (smul_zero (2 : ℤ[T;T⁻¹])).symm)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  have h4 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 2)) 1) ha
  rw [map_mul, map_ofNat, map_one, show (2 : ZMod 2) = 0 from rfl, mul_zero] at h4
  exact zero_ne_one h4

/-- The morphisms of the ribbon category between two objects are the morphisms of `Rep_q(G)`
between them. -/
theorem laurentRibbon_bijective_hom (X Y : (D.laurentRibbon hD).Obj) :
    Function.Bijective fun f : X ⟶ Y => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- The tensor product of two objects of the ribbon category is the tensor product of the
underlying objects of `Rep_q(G)`, and its unit is the trivial object. -/
theorem laurentRibbon_tensor_obj (X Y : (D.laurentRibbon hD).Obj) :
    (X ⊗ Y).obj = LusztigRep.tensorObj X.obj Y.obj ∧
      (𝟙_ (D.laurentRibbon hD).Obj).obj = LusztigRep.trivial G ℤ[T;T⁻¹] q :=
  ⟨rfl, rfl⟩

/-- The dual of an object of the ribbon category is the dual module with the contragredient
action. -/
theorem laurentRibbon_rightDual_obj (X : (D.laurentRibbon hD).Obj) :
    (Xᘁ).obj = @LusztigRep.dual _ _ _ _ _ _ G ℤ[T;T⁻¹] _ q X.obj X.property.1 :=
  rfl

end Category

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- The braiding of the ribbon category has the values of the braiding of `q^B` on highest
weight vectors, and its twist is a ribbon structure with the values of the ribbon structure of
`φ`. -/
theorem laurentRibbon_spec :
    letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
    FreeLusztigRep.IsRMatrixBraiding D ∧
      FreeLusztigRep.IsRibbonTwist D (D.laurentRibbon hD).twist :=
  (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec

/-- **The braiding on highest weight vectors**: the braiding of the ribbon category exchanges `v ⊗
w` into `q^B (x, y) • w ⊗ v`, for every vector `v` of degree `x` killed by all the divided powers
`E_i^(n)`, `n ≥ 1`, and every vector `w` of degree `y`. -/
theorem laurentRibbon_braiding_tmul (X Y : FreeLusztigRep G ℤ[T;T⁻¹] q) {x y : Λ} {v : X.obj.V}
    {w : Y.obj.V} (hv : v ∈ X.obj.weight x) (hw : w ∈ Y.obj.weight y)
    (hE : ∀ (i : I) (n : ℕ), n ≠ 0 → X.obj.ρ (E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) :
    ((D.laurentRibbon hD).braided.braiding X Y).hom.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] w) =
      ((D.qRoot ^ D.form x y : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • w ⊗ₜ[ℤ[T;T⁻¹]] v :=
  (D.laurentRibbon_spec hD).1 X Y x y v w hv hw hE

/-- **The twist on highest weight vectors**: the twist of the ribbon category multiplies every
vector `v` of degree `x` killed by all the divided powers `E_i^(n)`, `n ≥ 1`, by `(-1) ^ φ(x) * q^B
(x, x + 2ρ)`. -/
theorem laurentRibbon_twist_apply (X : FreeLusztigRep G ℤ[T;T⁻¹] q) {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x)
    (hE : ∀ (i : I) (n : ℕ), n ≠ 0 → X.obj.ρ (E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) :
    ((D.laurentRibbon hD).twist.hom.app X).hom.1 v =
      (((-1) ^ (D.parity x).val * D.qRoot ^ D.form x (x + G.twoRho) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        v :=
  (D.laurentRibbon_spec hD).2.2 X x v hv hE

/-- **The twist is a ribbon structure**: the twist is a twist of the braiding,
`θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)`, and `(θ_X)^* = θ_(X^*)`. -/
theorem isRibbon_laurentRibbon :
    letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
    TensorCat.IsRibbon (D.laurentRibbon hD).twist :=
  (D.laurentRibbon_spec hD).2.1

/-- **The braiding is unique**: a braiding of `Rep_q^fd(G)` that exchanges `v ⊗ w` into
`q^B (x, y) • w ⊗ v` for the highest weight vectors `v` is the braiding of the ribbon category. -/
theorem eq_laurentRibbon_braided (C : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q))
    (hC : ∀ (X Y : FreeLusztigRep G ℤ[T;T⁻¹] q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ (i : I) (n : ℕ), n ≠ 0 → X.obj.ρ (E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) →
      (C.braiding X Y).hom.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] w) =
        ((D.qRoot ^ D.form x y : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • w ⊗ₜ[ℤ[T;T⁻¹]] v) :
    C = (D.laurentRibbon hD).braided :=
  D.isRMatrixBraiding_unique laurentPolynomial_two_ne_zero (D.pow_ne_one_of_qRoot_eq_T hD) C
    (D.laurentRibbon hD).braided (fun X Y => hC X Y) (D.laurentRibbon_spec hD).1

/-- **The twist is unique**: a natural automorphism of the identity functor of `Rep_q^fd(G)`
that multiplies the highest weight vectors of degree `x` by `(-1) ^ φ(x) * q^B (x, x + 2ρ)` is
the twist of the ribbon category. -/
theorem eq_laurentRibbon_twist
    (θ : 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q))
    (hθ : ∀ (X : FreeLusztigRep G ℤ[T;T⁻¹] q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ (i : I) (n : ℕ), n ≠ 0 → X.obj.ρ (E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0) →
      (θ.hom.app X).hom.1 v =
        (((-1) ^ (D.parity x).val * D.qRoot ^ D.form x (x + G.twoRho) : ℤ[T;T⁻¹]ˣ) :
          ℤ[T;T⁻¹]) • v) :
    θ = (D.laurentRibbon hD).twist :=
  FreeLusztigRep.natIso_eq_of_isDomain laurentPolynomial_two_ne_zero
    (D.pow_ne_one_of_qRoot_eq_T hD) θ (D.laurentRibbon hD).twist
    (fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹])) hθ (D.laurentRibbon_spec hD).2.2

/-- **The braiding is the R-matrix braiding**: the braiding of the ribbon category is the
restriction to `X ⊗ Y` of the braiding of the generic fibres over the field of fractions, the
composite of the quasi-R-matrix, the multiplication by `q^B` and the exchange of the factors. -/
theorem laurentRibbon_braided_eq_braidedCategory :
    (D.laurentRibbon hD).braided =
      FreeLusztigRep.braidedCategory (D.pow_ne_one_of_qRoot_eq_T hD)
        (ReductiveDatum.isBraidingForm_zpow D.qRoot_zpow D.form_root D.form_symm) :=
  (D.eq_laurentRibbon_braided hD _ fun X Y _ _ _ _ hv hw hE =>
    FreeLusztigRep.braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero
      (D.pow_ne_one_of_qRoot_eq_T hD) D.qRoot_zpow D.form_symm D.form_root X Y hv
      (fun i => hE i 1 one_ne_zero) hw).symm

/-- **The twist is the twist of the pivotal structure**: the twist of the ribbon category is the
natural automorphism `θ` with `ψ_X = u_X ∘ θ_X`, where `ψ_X : X ≅ X**` is the pivotal isomorphism of
`φ`, the action of `K_2ρ` multiplied by the sign `(-1) ^ φ`, and `u_X` is the Drinfeld morphism of
the braiding of the ribbon category. -/
theorem laurentRibbon_twist_eq_twist :
    (D.laurentRibbon hD).twist =
      (letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
       FreeLusztigRep.twist (k := ℤ[T;T⁻¹]) (q := q) D.parity D.parity_root) := by
  refine (D.eq_laurentRibbon_twist hD _ fun X x v hv hE => ?_).symm
  rw [D.laurentRibbon_braided_eq_braidedCategory hD]
  exact FreeLusztigRep.twist_braidedCategory_hom_app_apply_zpow (D.pow_ne_one_of_qRoot_eq_T hD)
    D.qRoot_zpow D.form_symm D.form_root D.parity D.parity_root X hv
    (fun i => hE i 1 one_ne_zero)

/-- The braiding of the unit object with any object is the exchange of the factors. -/
theorem laurentRibbon_braiding_unit (Y : FreeLusztigRep G ℤ[T;T⁻¹] q) (a : ℤ[T;T⁻¹])
    (w : Y.obj.V) :
    ((D.laurentRibbon hD).braided.braiding (𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] q)) Y).hom.hom.1
        (a ⊗ₜ[ℤ[T;T⁻¹]] w) = w ⊗ₜ[ℤ[T;T⁻¹]] a :=
  letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  FreeLusztigRep.IsRMatrixBraiding.braiding_unit D (D.laurentRibbon_spec hD).1 Y a w

/-- The twist is the identity on the unit object. -/
theorem laurentRibbon_twist_unit :
    ((D.laurentRibbon hD).twist.hom.app (𝟙_ (FreeLusztigRep G ℤ[T;T⁻¹] q))).hom.1 = LinearMap.id :=
  letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  FreeLusztigRep.IsRibbonTwist.app_unit D _ (D.laurentRibbon_spec hD).2

end General

section Structure

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- The braiding and the twist of the ribbon category are Lusztig's braiding of `q^B` and the
automorphism of `φ`. -/
theorem laurentRibbon_isLusztigBraiding_and_isDrinfeldTwist :
    letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
    FreeLusztigRep.IsLusztigBraiding D ∧
      FreeLusztigRep.IsDrinfeldTwist D (D.laurentRibbon hD).twist :=
  letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  ⟨FreeLusztigRep.IsRMatrixBraiding.isLusztigBraiding laurentPolynomial_two_ne_zero
      (D.pow_ne_one_of_qRoot_eq_T hD) (D.laurentRibbon_spec hD).1,
    (FreeLusztigRep.natIso_eq_of_isDomain laurentPolynomial_two_ne_zero
        (D.pow_ne_one_of_qRoot_eq_T hD) _ (FreeLusztigRep.twist D.parity D.parity_root)
        (fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : ℤ[T;T⁻¹]ˣ) :
          ℤ[T;T⁻¹])) (D.laurentRibbon_spec hD).2.2 fun X =>
          (FreeLusztigRep.isDrinfeldTwist_twist D).isTwistAt (D.laurentRibbon_spec hD).1 X).symm ▸
      FreeLusztigRep.isDrinfeldTwist_twist D⟩

/-- **The braiding and the twist are those of the data**: for every structure
`R : LusztigRibbonData D` over the ring of definition the braiding, on the objects that are free
of finite rank, and the twist are those of the ribbon category. -/
theorem braided_eq_and_twist_eq (R : LusztigRibbonData D) :
    (letI := R.braided;
      ObjectProperty.fullBraidedSubcategory (LusztigRep.isFiniteFree G ℤ[T;T⁻¹] q)) =
        (D.laurentRibbon hD).braided ∧ R.twist = (D.laurentRibbon hD).twist := by
  obtain ⟨h1, h2⟩ := D.laurentRibbon_isLusztigBraiding_and_isDrinfeldTwist hD
  have hb := FreeLusztigRep.IsLusztigBraiding.braidedCategory_eq _ _
    (@FreeLusztigRep.isLusztigBraiding_restrict _ _ _ _ _ _ G ℤ[T;T⁻¹] _ q D R.braided
      R.isLusztigBraiding) h1
  exact ⟨hb, FreeLusztigRep.IsDrinfeldTwist.eq_of_braided_eq hb R.isDrinfeldTwist h2⟩

/-- **Footnote 3 of the source, uniqueness of the form**: for a semisimple group, where a
nonzero multiple of every weight is a combination of the simple roots, the form `B` is
determined by `d`, and `d` by `q = T ^ d`; the ribbon category then depends on the data only
through the homomorphism `φ`. -/
theorem laurentRibbon_eq_of_parity_eq
    (hG : ∀ y : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ AddSubgroup.closure (Set.range G.root))
    (D' : RibbonDatum G ℤ[T;T⁻¹] q) (hD' : (D'.qRoot : ℤ[T;T⁻¹]) = T 1)
    (hφ : D.parity = D'.parity) : D.laurentRibbon hD = D'.laurentRibbon hD' := by
  have hd : D.denom = D'.denom := by
    by_contra hne
    refine laurentPolynomial_T_ne_one (sub_ne_zero.mpr hne) ?_
    rw [sub_eq_add_neg, T_add, ← D.val_eq_T_denom hD, D'.val_eq_T_denom hD', ← T_add,
      add_neg_cancel, T_zero]
  have hf : D.form = D'.form := form_eq_of_denom_eq D D' hG hd
  have hq : D.qRoot = D'.qRoot := Units.ext (hD.trans hD'.symm)
  have hDD : D = D' := by
    cases D
    cases D'
    cases hd
    cases hf
    cases hq
    cases hφ
    rfl
  subst hDD
  rfl

end Structure

section Vector

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum sl2 ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- **Example 1.19 of the source, as a matrix**: for `SL₂` the braiding of the ribbon category on
the tensor square of the vector representation is the matrix `σ⁻¹ (q, 0, 0, 0; 0, 1, 0, 0; 0, q -
q⁻¹, 1, 0; 0, 0, 0, q)` in the basis `v₋ ⊗ v₋`, `v₋ ⊗ v₊`, `v₊ ⊗ v₋`, `v₊ ⊗ v₊`, followed by the
exchange of the factors; here `σ = q^B (1, 1)` is the image of `q ^ (1/2)`. -/
theorem laurentRibbon_braiding_sl2Vect :
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1 =
      (TensorProduct.comm ℤ[T;T⁻¹] (Fin 2 → ℤ[T;T⁻¹]) (Fin 2 → ℤ[T;T⁻¹])).toLinearMap ∘ₗ
        Matrix.toLin (sl2VectTensorBasis ℤ[T;T⁻¹]) (sl2VectTensorBasis ℤ[T;T⁻¹])
          ((((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
            !![(q : ℤ[T;T⁻¹]), 0, 0, 0; 0, 1, 0, 0;
              0, (q : ℤ[T;T⁻¹]) - ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]), 1, 0;
              0, 0, 0, (q : ℤ[T;T⁻¹])]) :=
  FreeLusztigRep.braiding_sl2Vect_eq_comm_comp_toLin (D.laurentRibbon hD).braided
    (χ := D.bicharacter) (D.laurentRibbon_spec hD).1 rfl
    (by rw [D.bicharacter_sl2 1 (-1), mul_neg, mul_one, zpow_neg, zpow_one]; rfl)
    D.bicharacter_one_one_sq

/-- For `SL₂` the braiding of the ribbon category on the tensor square of the vector representation
multiplies `v₊ ⊗ v₊` by `σ⁻¹ q = σ` and sends `v₋ ⊗ v₊` to
`σ⁻¹ (v₊ ⊗ v₋ + (q - q⁻¹) v₋ ⊗ v₊)`, where `σ = q^B (1, 1)`. -/
theorem laurentRibbon_braiding_sl2Vect_tmul :
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
      ((((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (q : ℤ[T;T⁻¹])) •
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
      (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) +
          ((q : ℤ[T;T⁻¹]) - ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) •
            (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) :=
  letI : BraidedCategory (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  have h := FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector_tmul D (D.laurentRibbon_spec hD).1
  ⟨h.2.2.2, h.2.1⟩

/-- For `SL₂` the twist of the ribbon category multiplies the vector representation by
`(-1) ^ φ(1) * σ ^ 3`, where `σ = q^B (1, 1)` is the image of `q ^ (1/2)`: by `q ^ (3/2)` for
`φ = 0` and by `-q ^ (3/2)` for the nonzero `φ`. -/
theorem laurentRibbon_twist_sl2Vect :
    ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
      (((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        LinearMap.id :=
  letI : BraidedCategory (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  FreeLusztigRep.IsRibbonTwist.app_sl2Vector D _ (D.laurentRibbon_spec hD).2

/-- For `SL₂` the twist of the ribbon category multiplies the highest weight vector `v₊ ⊗ v₊` of the
tensor square of the vector representation by `σ ^ 8 = q ^ 4`, for both values of `φ`: the twist of
the module of highest weight `2`. -/
theorem laurentRibbon_twist_tensor_sl2Vect :
    ((D.laurentRibbon hD).twist.hom.app
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
      (((D.qRoot ^ D.form 1 1) ^ 8 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) :=
  letI : BraidedCategory (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  FreeLusztigRep.IsRibbonTwist.app_tensor_sl2Vector D _ (D.laurentRibbon_spec hD).1
    (D.laurentRibbon_spec hD).2

/-- **Footnote 3 of the source for `SL₂`**: the integer `d` is a multiple of the determinant
`2` of the Cartan matrix, the form is `B(x, y) = x y / 2`, and two data with the same `φ` have
the same ribbon category. -/
theorem laurentRibbon_sl2_eq_of_parity_eq (D' : RibbonDatum sl2 ℤ[T;T⁻¹] q)
    (hD' : (D'.qRoot : ℤ[T;T⁻¹]) = T 1) :
    Even D.denom ∧ (∀ x y : ℤ, 2 * D.form x y = D.denom * (x * y)) ∧
      (D.parity = D'.parity → D.laurentRibbon hD = D'.laurentRibbon hD') := by
  refine ⟨even_denom_sl2 D, two_mul_form_sl2 D, D.laurentRibbon_eq_of_parity_eq hD ?_ D' hD'⟩
  intro y
  refine ⟨2, two_ne_zero, ?_⟩
  have h : (2 : ℤ) • y = y • sl2.root 0 := by
    change (2 : ℤ) • y = y • ((1 : ℤ) + 1)
    rw [smul_eq_mul, smul_eq_mul]
    ring
  rw [h]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) y

/-- **The braiding is not its reverse**: for `SL₂` the braiding of the ribbon category differs from
the braiding `(c_(Y,X))⁻¹`, which has the values `q^(-B) (x, y)` on highest weight vectors. -/
theorem laurentRibbon_braided_ne_reverseBraiding :
    (D.laurentRibbon hD).braided ≠
      @reverseBraiding (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) FreeLusztigRep.instCategory
        FreeLusztigRep.instMonoidalCategory (D.laurentRibbon hD).braided := by
  intro h
  have h1 : ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1 =
      ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).inv.hom.1 :=
    congrArg (fun B : BraidedCategory (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) =>
      (B.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1) h
  have h00 := (D.laurentRibbon_braiding_sl2Vect_tmul hD).1
  have hinv := congrArg (fun f => f.hom.1
    ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])))
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom_inv_id
  change ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).inv.hom.1
    (((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
      ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
        (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))) =
    (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])
    at hinv
  have h2 : ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
      (((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))) =
      ((((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (q : ℤ[T;T⁻¹]) *
          ((((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (q : ℤ[T;T⁻¹]))) •
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) :=
    (congrArg _ h00).trans ((map_smul _ _ _).trans ((congrArg _ h00).trans (smul_smul _ _ _)))
  have h3 := h2.symm.trans ((LinearMap.congr_fun h1 _).trans hinv)
  have hσ : (D.qRoot ^ D.form 1 1) ^ 2 = q := D.bicharacter_one_one_sq
  have hc : (D.qRoot ^ D.form 1 1)⁻¹ * q * ((D.qRoot ^ D.form 1 1)⁻¹ * q) = q := by
    rw [mul_mul_mul_comm, ← mul_inv, ← sq, hσ, inv_mul_cancel_left]
  rw [← Units.val_mul, ← Units.val_mul, hc] at h3
  have hq1 : (q : ℤ[T;T⁻¹]) = 1 :=
    LusztigRep.smul_tmul_single_zero_injective ℤ[T;T⁻¹] (h3.trans (one_smul _ _).symm)
  exact D.pow_ne_one_of_qRoot_eq_T hD 1 one_ne_zero (by rw [pow_one]; exact Units.ext hq1)

/-- The square of the scalar `(-1) ^ φ(1) * σ ^ 3` of the twist of `SL₂` on the vector
representation is `q ^ 3`. -/
theorem twist_scalar_mul_self :
    ((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) *
      ((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3) = q ^ 3 := by
  have hσ : (D.qRoot ^ D.form 1 1) ^ 2 = q := D.bicharacter_one_one_sq
  rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← pow_add]
  exact (pow_mul (D.qRoot ^ D.form 1 1) 2 3).trans (congrArg (fun u => u ^ 3) hσ)

/-- **The twist is not its inverse**: for `SL₂` the twist of the ribbon category differs from its
inverse, which multiplies the vector representation by `± q ^ (-3/2)`. -/
theorem laurentRibbon_twist_ne_symm :
    (D.laurentRibbon hD).twist ≠ (D.laurentRibbon hD).twist.symm := by
  intro h
  have h1 : ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
      ((D.laurentRibbon hD).twist.inv.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 :=
    congrArg (fun θ : 𝟭 (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) =>
      (θ.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1) h
  have ht : ∀ v : Fin 2 → ℤ[T;T⁻¹],
      ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 v =
        (((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v :=
    fun v => LinearMap.congr_fun (D.laurentRibbon_twist_sl2Vect hD) v
  have hinv := congrArg (fun f => f.hom.1 (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))
    ((D.laurentRibbon hD).twist.hom_inv_id_app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q))
  change ((D.laurentRibbon hD).twist.inv.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1
    (((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1
      (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) = (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) at hinv
  have h2 : (((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      ((((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) = Pi.single 0 1 :=
    (ht _).symm.trans ((congrArg _ (ht _).symm).trans ((LinearMap.congr_fun h1 _).trans hinv))
  have h3 := congrFun h2 0
  rw [smul_smul, ← Units.val_mul, D.twist_scalar_mul_self, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h3
  exact D.pow_ne_one_of_qRoot_eq_T hD 3 (by decide) (Units.ext h3)

/-- **The twist is not the identity**: for `SL₂` the twist of the ribbon category is not the
identity automorphism of the identity functor. -/
theorem laurentRibbon_twist_ne_refl :
    (D.laurentRibbon hD).twist ≠ Iso.refl (𝟭 (FreeLusztigRep sl2 ℤ[T;T⁻¹] q)) := by
  intro h
  have ht := D.laurentRibbon_twist_sl2Vect hD
  rw [h] at ht
  have h0 := congrArg (fun f : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (Fin 2 → ℤ[T;T⁻¹]) =>
    f (Pi.single 0 1) 0) ht
  change (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) 0 =
    ((((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      (LinearMap.id : (Fin 2 → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] (Fin 2 → ℤ[T;T⁻¹])))
      (Pi.single 0 1) 0 at h0
  rw [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h0
  have h1 : ((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) = 1 :=
    Units.ext h0.symm
  have h3 := D.twist_scalar_mul_self
  rw [h1, one_mul] at h3
  exact D.pow_ne_one_of_qRoot_eq_T hD 3 (by decide) h3.symm

end Vector

section Transparent

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum sl2 ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- **The vector representation is not transparent**: for `SL₂` the double braiding
`c_(V,V) ∘ c_(V,V)` of the vector representation with itself multiplies `v₊ ⊗ v₊` by `q`, so
that it is not the identity: `V` does not lie in the Müger centre of `Rep_q^fd(SL₂)`, the
subcategory of the objects `X` with `c_(Y,X) ∘ c_(X,Y) = id` for every `Y`. -/
theorem laurentRibbon_braiding_braiding_sl2Vect :
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        (((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))) =
        (q : ℤ[T;T⁻¹]) • ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
      ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom ≫
        ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom ≠
        𝟙 (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) := by
  have h00 := (D.laurentRibbon_braiding_sl2Vect_tmul hD).1
  have hσ : (D.qRoot ^ D.form 1 1) ^ 2 = q := D.bicharacter_one_one_sq
  have hc : (D.qRoot ^ D.form 1 1)⁻¹ * q * ((D.qRoot ^ D.form 1 1)⁻¹ * q) = q := by
    rw [mul_mul_mul_comm, ← mul_inv, ← sq, hσ, inv_mul_cancel_left]
  have h2 : ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
      (((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))) =
      (q : ℤ[T;T⁻¹]) • ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
        (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) := by
    refine (congrArg _ h00).trans ((map_smul _ _ _).trans ((congrArg _ h00).trans
      ((smul_smul _ _ _).trans ?_)))
    rw [← Units.val_mul, ← Units.val_mul, hc]
    rfl
  refine ⟨h2, fun h => ?_⟩
  have h3 := congrArg (fun f : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗
      FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗
        FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q =>
    f.hom.1 ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
      (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]))) h
  have hq1 : (q : ℤ[T;T⁻¹]) = 1 :=
    LusztigRep.smul_tmul_single_zero_injective ℤ[T;T⁻¹]
      (h2.symm.trans (h3.trans (one_smul _ _).symm))
  exact D.pow_ne_one_of_qRoot_eq_T hD 1 one_ne_zero (by rw [pow_one]; exact Units.ext hq1)

end Transparent

section Pairing

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum sl2 ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- **The braiding on the invariant vector**: for `SL₂` the braiding of the ribbon category
multiplies the invariant vector `v₊ ⊗ v₋ - q⁻¹ v₋ ⊗ v₊` of the tensor square of the vector
representation by `-σ⁻³`, where `σ = q^B (1, 1)` is the image of `q ^ (1/2)`. With the value `σ` on
`v₊ ⊗ v₊` these are the two eigenvalues `A` and `-A⁻³` of the braiding `A • 1 + A⁻¹ • (cup ∘ cap)`
of the Temperley–Lieb category, for `A = σ`. -/
theorem laurentRibbon_braiding_sl2Vect_singlet :
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) -
          ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
            (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
      (-(((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 3) •
        ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) -
          ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
            (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) :=
  FreeLusztigRep.braiding_sl2Vect_singlet (D.laurentRibbon hD).braided (χ := D.bicharacter)
    (D.laurentRibbon_spec hD).1 rfl
    (by rw [D.bicharacter_sl2 1 (-1), mul_neg, mul_one, zpow_neg, zpow_one]; rfl)
    D.bicharacter_one_one_sq

/-- **The braiding on the invariant pairings**: for `SL₂` the braiding of the ribbon category
multiplies every morphism `e : V ⊗ V ⟶ 𝟙` from the tensor square of the vector representation to the
unit object by `-σ⁻³`, where `σ = q^B (1, 1)` is the image of `q ^ (1/2)`. -/
theorem laurentRibbon_pairing_comp_braiding_sl2Vect
    (e : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶
      𝟙_ (FreeLusztigRep sl2 ℤ[T;T⁻¹] q)) :
    e.hom.1 ∘ₗ ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1 =
      (-(((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 3) • e.hom.1 :=
  FreeLusztigRep.hom_comp_braiding_sl2Vect (D.laurentRibbon hD).braided (χ := D.bicharacter)
    (D.laurentRibbon_spec hD).1 rfl
    (by rw [D.bicharacter_sl2 1 (-1), mul_neg, mul_one, zpow_neg, zpow_one])
    D.bicharacter_one_one_sq e

/-- For `SL₂` the inverse of the twist of the ribbon category multiplies the vector representation
by the inverse of `(-1) ^ φ(1) * σ ^ 3`: by `-q ^ (-3/2)` for the nonzero `φ`, the ribbon element
`-A⁻³` of the source on the object `[1]` of the Temperley–Lieb category, `q = A ^ 2`. -/
theorem laurentRibbon_twist_inv_sl2Vect :
    ((D.laurentRibbon hD).twist.inv.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
      ((((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  have hinv := congrArg (fun f => f.hom.1 v)
    ((D.laurentRibbon hD).twist.hom_inv_id_app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q))
  change ((D.laurentRibbon hD).twist.inv.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1
    (((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 v) = v at hinv
  rw [D.laurentRibbon_twist_sl2Vect hD, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    at hinv
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  conv_rhs => rw [← hinv]
  rw [smul_smul, Units.inv_mul, one_smul]

/-- **The twisted braiding on the invariant pairings**: for `SL₂` and every morphism
`e : V ⊗ V ⟶ 𝟙` from the tensor square of the vector representation to the unit object,
`e ∘ (θ_V ⊗ id) ∘ c_(V,V) = -(-1) ^ φ(1) • e` for the braiding `c` and the twist `θ` of the
pair: the Frobenius–Schur indicator of `V` is `1` for the nonzero `φ` and `-1` for `φ = 0`. -/
theorem laurentRibbon_braiding_twist_pairing_sl2Vect
    (e : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶
      𝟙_ (FreeLusztigRep sl2 ℤ[T;T⁻¹] q)) :
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
        (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom ≫
      ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ▷
        FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ≫ e =
      (-(-1) ^ (D.parity 1).val : ℤ[T;T⁻¹]) • e := by
  have hss : ((D.qRoot ^ D.form 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := Units.mul_inv _
  have ht : (((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      (-(((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 3) =
      -(-1) ^ (D.parity 1).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
    linear_combination (-(-1) ^ (D.parity 1).val *
      (((D.qRoot ^ D.form 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 *
        (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 +
      ((D.qRoot ^ D.form 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) + 1)) * hss
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext ?_)
  exact (RestrictedUq.comp_map_comp_eq_smul e.hom.1
    ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
      (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
    ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1
    (D.laurentRibbon_twist_sl2Vect hD)
    (D.laurentRibbon_pairing_comp_braiding_sl2Vect hD e)).trans
    (congrArg (fun a : ℤ[T;T⁻¹] => a • e.hom.1) ht)

/-- **The invariant pairing of the vector representation and the identity `ev = ev ∘ (θ ⊗ id) ∘ σ`
of the source**: for `SL₂` there is a morphism `ev : V ⊗ V ⟶ 𝟙` from the tensor square of the vector
representation to the unit object with `ev (v₊ ⊗ v₋) = q`, `ev (v₋ ⊗ v₊) = -1` and `ev (v₊ ⊗ v₊) =
ev (v₋ ⊗ v₋) = 0`, a nondegenerate pairing; it satisfies `ev = ev ∘ (θ_V ⊗ id) ∘ c_(V,V)` for the
braiding `c` and the twist `θ` of the ribbon category exactly when `φ` is the nonzero homomorphism.
-/
theorem exists_pairing_sl2Vect_laurentRibbon :
    ∃ ev : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶
        𝟙_ (FreeLusztigRep sl2 ℤ[T;T⁻¹] q),
      ev.hom.1 ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹])) = (q : ℤ[T;T⁻¹]) ∧
        ev.hom.1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) = (-1 : ℤ[T;T⁻¹]) ∧
        ev.hom.1 ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) = (0 : ℤ[T;T⁻¹]) ∧
        ev.hom.1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹])) = (0 : ℤ[T;T⁻¹]) ∧
        (((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
            (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom ≫
          ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ▷
            FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ≫ ev = ev ↔ D.parity 1 = 1) := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨FreeLusztigRep.sl2VectPairing ℤ[T;T⁻¹] q,
    (LusztigRep.cgCounit_up_down ℤ[T;T⁻¹] q 1).trans (mul_one _),
    LusztigRep.cgCounit_down_up ℤ[T;T⁻¹] q 1, LusztigRep.cgCounit_up_up ℤ[T;T⁻¹] q 1,
    LusztigRep.cgCounit_down_down ℤ[T;T⁻¹] q 1, ?_⟩
  rw [D.laurentRibbon_braiding_twist_pairing_sl2Vect hD]
  rcases h2 (D.parity 1) with h | h
  · rw [h]
    refine ⟨fun he => ?_, fun h01 => absurd h01 (by decide)⟩
    have h1 := congrArg (fun f : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗
        FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶ 𝟙_ (FreeLusztigRep sl2 ℤ[T;T⁻¹] q) =>
      (f.hom.1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
        (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) : ℤ[T;T⁻¹])) he
    change (-(-1) ^ (0 : ZMod 2).val : ℤ[T;T⁻¹]) •
        LusztigRep.cgCounit ℤ[T;T⁻¹] q 1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
      LusztigRep.cgCounit ℤ[T;T⁻¹] q 1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
        (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) at h1
    rw [LusztigRep.cgCounit_down_up, ZMod.val_zero, pow_zero, smul_eq_mul, neg_mul_neg,
      one_mul] at h1
    exact absurd (by linear_combination h1) laurentPolynomial_two_ne_zero
  · rw [h]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [ZMod.val_one, pow_one, neg_neg, one_smul]

end Pairing

section Concrete

/-- **`SL₂` with `d = 2` and `q = T ^ 2`**, for both homomorphisms `φ`: the data exist, and on the
tensor square of the vector representation the braiding of the ribbon category multiplies `v₊ ⊗ v₊`
by `T = q ^ (1/2)` and sends `v₋ ⊗ v₊` to `T⁻¹ (v₊ ⊗ v₋ + (T ^ 2 - T ^ (-2)) v₋ ⊗ v₊)`, the values
of the R-matrix `q ^ (-1/2) (q, 0, 0, 0; 0, 1, 0, 0; 0, q - q⁻¹, 1, 0; 0, 0, 0, q)` of Example 1.19
of the source; the twist multiplies the vector representation by `(-1) ^ φ(1) * T ^ 3`. -/
theorem exists_laurentRibbon_sl2 (φ : ℤ →+ ZMod 2) :
    ∃ (q : ℤ[T;T⁻¹]ˣ) (D : RibbonDatum sl2 ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1),
      (q : ℤ[T;T⁻¹]) = T 2 ∧ D.denom = 2 ∧ D.parity = φ ∧
      ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
        (T 1 : ℤ[T;T⁻¹]) • ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
          (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
      ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
          ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
        (T (-1) : ℤ[T;T⁻¹]) •
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) +
            ((T 2 : ℤ[T;T⁻¹]) - T (-2)) •
              (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
                (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
      ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
        ((-1) ^ (φ 1).val * (T 3 : ℤ[T;T⁻¹])) • LinearMap.id := by
  obtain ⟨D, hd, hs, hf, hp⟩ :=
    RibbonDatum.exists_sl2 ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit φ
  have hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1 := by
    rw [hs]
    rfl
  have hq : ((((isUnit_T (R := ℤ) 1).unit ^ 2 : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = T 2 := by
    rw [D.val_eq_T_denom hD, hd]
  have hqinv : (((((isUnit_T (R := ℤ) 1).unit ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = T (-2) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← T_add]; exact T_zero)
  have hσ : ((D.qRoot ^ D.form 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := by
    rw [hf, mul_one, zpow_one, hD]
  have hσinv : (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hσ, ← T_add]; exact T_zero)
  refine ⟨_, D, hD, hq, hd, hp, ?_, ?_, ?_⟩
  · rw [(D.laurentRibbon_braiding_sl2Vect_tmul hD).1, hσinv, hq, ← T_add]
    rfl
  · rw [(D.laurentRibbon_braiding_sl2Vect_tmul hD).2, hσinv, hq, hqinv]
    rfl
  · rw [D.laurentRibbon_twist_sl2Vect hD, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hσ, T_pow, hp]
    norm_num

end Concrete

section ConcretePairing

/-- **`SL₂` with `d = 2`, `q = T ^ 2` and the nonzero `φ`, against the Temperley–Lieb category of
the source for `A = T`**: the data exist; the braiding of the ribbon category multiplies the
invariant vector `v₊ ⊗ v₋ - T⁻² v₋ ⊗ v₊` of the tensor square of the vector representation by
`-T⁻³`, which with the value `T` on `v₊ ⊗ v₊` gives the eigenvalues `A` and `-A⁻³` of the braiding
`A • 1 + A⁻¹ • (cup ∘ cap)`; the inverse of the twist multiplies the vector representation by
`-T⁻³`, the ribbon element `-A⁻³` on `[1]`; and there is an invariant pairing `ev : V ⊗ V ⟶ 𝟙` with
`ev (v₊ ⊗ v₋) = T ^ 2`, `ev (v₋ ⊗ v₊) = -1` and `ev = ev ∘ (θ_V ⊗ id) ∘ c_(V,V)`. -/
theorem exists_laurentRibbon_sl2_temperleyLieb (φ : ℤ →+ ZMod 2) (hφ : φ 1 = 1) :
    ∃ (q : ℤ[T;T⁻¹]ˣ) (D : RibbonDatum sl2 ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1),
      (q : ℤ[T;T⁻¹]) = T 2 ∧ D.denom = 2 ∧ D.parity = φ ∧
      ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
          (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.hom.1
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) -
            (T (-2) : ℤ[T;T⁻¹]) • (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) =
        (-T (-3) : ℤ[T;T⁻¹]) •
          ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) -
            (T (-2) : ℤ[T;T⁻¹]) • (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
              (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) ∧
      ((D.laurentRibbon hD).twist.inv.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom.1 =
        (-T (-3) : ℤ[T;T⁻¹]) • LinearMap.id ∧
      ∃ ev : FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⊗ FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q ⟶
          𝟙_ (FreeLusztigRep sl2 ℤ[T;T⁻¹] q),
        ev.hom.1 ((Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹])) = (T 2 : ℤ[T;T⁻¹]) ∧
          ev.hom.1 ((Pi.single 1 1 : Fin 2 → ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]]
            (Pi.single 0 1 : Fin 2 → ℤ[T;T⁻¹])) = (-1 : ℤ[T;T⁻¹]) ∧
          ((D.laurentRibbon hD).braided.braiding (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)
              (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q)).hom ≫
            ((D.laurentRibbon hD).twist.hom.app (FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ▷
              FreeLusztigRep.sl2Vect ℤ[T;T⁻¹] q) ≫ ev = ev := by
  obtain ⟨D, hd, hs, hf, hp⟩ :=
    RibbonDatum.exists_sl2 ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit φ
  have hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1 := by
    rw [hs]
    rfl
  have hq : ((((isUnit_T (R := ℤ) 1).unit ^ 2 : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = T 2 := by
    rw [D.val_eq_T_denom hD, hd]
  have hqinv : (((((isUnit_T (R := ℤ) 1).unit ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) = T (-2) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← T_add]; exact T_zero)
  have hσ : ((D.qRoot ^ D.form 1 1 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := by
    rw [hf, mul_one, zpow_one, hD]
  have hσinv : (((D.qRoot ^ D.form 1 1)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hσ, ← T_add]; exact T_zero)
  have hθinv : ((((-1) ^ (D.parity 1).val * (D.qRoot ^ D.form 1 1) ^ 3)⁻¹ : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = -T (-3) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, hσ, T_pow, hp, hφ, ZMod.val_one, pow_one, neg_one_mul, neg_mul_neg,
      ← T_add]
    exact T_zero
  obtain ⟨ev, h1, h2, -, -, hiff⟩ := D.exists_pairing_sl2Vect_laurentRibbon hD
  refine ⟨_, D, hD, hq, hd, hp, ?_, ?_, ev, h1.trans hq, h2, hiff.mpr (hp ▸ hφ)⟩
  · have h := D.laurentRibbon_braiding_sl2Vect_singlet hD
    rw [hσinv, hqinv, T_pow] at h
    exact h
  · rw [D.laurentRibbon_twist_inv_sl2Vect hD, hθinv]

end ConcretePairing

section Torus

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum (torus Λ) ℤ[T;T⁻¹] q) (hD : (D.qRoot : ℤ[T;T⁻¹]) = T 1)

/-- **The case of a torus**, where there are no roots: the braiding of the ribbon category is the
exchange of the factors multiplied by `q^B`, on all tensors of homogeneous vectors, and the twist
multiplies every vector of degree `x` by `(-1) ^ φ(x) * q^B (x, x)`. -/
theorem laurentRibbon_torus (X Y : FreeLusztigRep (torus Λ) ℤ[T;T⁻¹] q) {x y : Λ} {v : X.obj.V}
    {w : Y.obj.V} (hv : v ∈ X.obj.weight x) (hw : w ∈ Y.obj.weight y) :
    ((D.laurentRibbon hD).braided.braiding X Y).hom.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] w) =
        ((D.qRoot ^ D.form x y : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • w ⊗ₜ[ℤ[T;T⁻¹]] v ∧
      ((D.laurentRibbon hD).twist.hom.app X).hom.1 v =
        (((-1) ^ (D.parity x).val * D.qRoot ^ D.form x x : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v :=
  letI : BraidedCategory (FreeLusztigRep (torus Λ) ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  ⟨(D.laurentRibbon_spec hD).1 X Y x y v w hv hw (fun i => i.elim0),
    FreeLusztigRep.IsRibbonTwist.app_torus (D.laurentRibbon_spec hD).2 X hv⟩

end Torus

end RibbonDatum

end QuantumGroup
