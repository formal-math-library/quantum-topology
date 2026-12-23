import Canon.RingTheory.HopfAlgebra.Representation
import Canon.Hopf.FDRep.Sanity
import Canon.Hopf.QuantumTrace.Sanity
import Canon.Hopf.Ribbon.Sanity

/-!
# Tests for finite-dimensional representations, pivotal elements and the quantum trace

The tests of `HopfAlgebra.FDRep` and `HopfAlgebra.FDRep.Hom`, the objects and the morphisms of
the category of finite-dimensional representations of an algebra `U` over a field `k`, and of
`HopfAlgebra.PivotalElement` and `HopfAlgebra.FDRep.quantumTrace` for a Hopf algebra `U`.

* Objects and morphisms: the objects are the left `U`-modules that are finite-dimensional over
  `k`, the morphisms are the `k`-linear maps that commute with the action of every element of
  `U`, composed as maps; the category is equivalent to `Hopf.FDRep k U`, and over a monoid
  algebra its objects are the representations of the monoid. Examples over the Laurent
  polynomials `ℚ[T;T⁻¹]`: the characters `T ↦ c`, the sum of `T ↦ 2` and `T ↦ 1/2`, and the
  inclusion of the first line; the flip of that sum is not a morphism, and no space of infinite
  dimension is an object.
* Pivotal elements: a pivotal element is a group-like unit `g` with `S²(x) = g x g⁻¹`. Examples:
  `T n` in `ℚ[T;T⁻¹]`; the generator `g` of Sweedler's algebra, which is its only pivotal element;
  `K` in quantum `𝔰𝔩₂`, whose inverse is not pivotal; the central elements of a group. In the
  ground field only `1` is pivotal.
* The quantum trace: it is `Tr(ρ(g) ∘ f) = Tr(f ∘ ρ(g))`; it is cyclic, multiplicative on tensor
  products, the ordinary trace on a trivial representation and at `g = 1`; its values on the
  examples above.
-/

namespace HopfAlgebra.RepresentationSanity

open CategoryTheory TensorProduct

universe u v w

/-! ### Objects and morphisms -/

section Category

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

/-- The object of `Hopf.FDRep k U` with the same space and the same action. -/
def toHopf (X : FDRep k U) : Hopf.FDRep k U := ⟨X.carrier, X.ρ⟩

/-- The object of `HopfAlgebra.FDRep k U` with the same space and the same action. -/
def ofHopf (M : Hopf.FDRep k U) : FDRep k U := ⟨M.V, M.ρ⟩

/-- Going to `Hopf.FDRep k U` and back changes nothing. -/
theorem ofHopf_toHopf (X : FDRep k U) : ofHopf (toHopf X) = X := rfl

/-- Coming from `Hopf.FDRep k U` and going back changes nothing. -/
theorem toHopf_ofHopf (M : Hopf.FDRep k U) : toHopf (ofHopf M) = M := rfl

/-- A linear map between two objects underlies a morphism exactly when it commutes with the
action of every element of the algebra. -/
theorem exists_hom_iff {X Y : FDRep k U} (f : X →ₗ[k] Y) :
    (∃ F : X ⟶ Y, F.toLinearMap = f) ↔ ∀ (a : U) (x : X), f (X.ρ a x) = Y.ρ a (f x) := by
  constructor
  · rintro ⟨F, rfl⟩ a x
    exact LinearMap.congr_fun (F.comm a) x
  · intro h
    exact ⟨⟨f, fun a => LinearMap.ext fun x => h a x⟩, rfl⟩

/-- Agreement with `Hopf.IsRepHom`: the morphisms are the homomorphisms of representations. -/
theorem exists_hom_iff_isRepHom {X Y : FDRep k U} (f : X →ₗ[k] Y) :
    (∃ F : X ⟶ Y, F.toLinearMap = f) ↔ Hopf.IsRepHom X.ρ Y.ρ f :=
  ⟨fun ⟨F, hF⟩ => hF ▸ F.comm, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- Morphisms are composed as maps. -/
theorem comp_toLinearMap {X Y Z : FDRep k U} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

/-- The identity morphism is the identity map. -/
theorem id_toLinearMap (X : FDRep k U) : (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := rfl

/-- Two morphisms with the same values are equal. -/
theorem hom_ext_apply {X Y : FDRep k U} {f g : X ⟶ Y}
    (h : ∀ x : X, f.toLinearMap x = g.toLinearMap x) : f = g :=
  FDRep.Hom.ext (LinearMap.ext h)

/-- Agreement with `Hopf.FDRep`: the functor to the category `Hopf.FDRep k U` that keeps the
space, the action and the map of a morphism. -/
def toHopfFunctor : FDRep k U ⥤ Hopf.FDRep k U where
  obj := toHopf
  map f := ⟨f.toLinearMap, f.comm⟩

/-- The functor to `Hopf.FDRep k U` keeps the map of a morphism. -/
theorem toHopfFunctor_map_val {X Y : FDRep k U} (f : X ⟶ Y) :
    ((toHopfFunctor (k := k) (U := U)).map f).1 = f.toLinearMap := rfl

/-- The two categories of finite-dimensional representations of the library are equivalent. -/
theorem toHopfFunctor_isEquivalence :
    (toHopfFunctor : FDRep k U ⥤ Hopf.FDRep k U).IsEquivalence :=
  have : (toHopfFunctor : FDRep k U ⥤ Hopf.FDRep k U).Faithful :=
    ⟨fun {X Y} f g h => FDRep.Hom.ext (congrArg Subtype.val h)⟩
  have : (toHopfFunctor : FDRep k U ⥤ Hopf.FDRep k U).Full :=
    ⟨fun {X Y} g => ⟨⟨g.1, g.2⟩, rfl⟩⟩
  have : (toHopfFunctor : FDRep k U ⥤ Hopf.FDRep k U).EssSurj :=
    ⟨fun M => ⟨ofHopf M, ⟨Iso.refl _⟩⟩⟩
  { }

/-- An isomorphism of representations is a bijective morphism. -/
theorem isIso_iff_bijective {X Y : FDRep k U} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.toLinearMap := by
  constructor
  · intro h
    have h1 : (inv f).toLinearMap ∘ₗ f.toLinearMap = LinearMap.id :=
      congrArg FDRep.Hom.toLinearMap (IsIso.hom_inv_id f)
    have h2 : f.toLinearMap ∘ₗ (inv f).toLinearMap = LinearMap.id :=
      congrArg FDRep.Hom.toLinearMap (IsIso.inv_hom_id f)
    exact Function.bijective_iff_has_inverse.2
      ⟨(inv f).toLinearMap, LinearMap.congr_fun h1, LinearMap.congr_fun h2⟩
  · intro h
    let e := LinearEquiv.ofBijective f.toLinearMap h
    have he (y : Y) : f.toLinearMap (e.symm y) = y := e.apply_symm_apply y
    let g : Y ⟶ X := ⟨e.symm.toLinearMap, fun a => LinearMap.ext fun y => h.1 (by
      have hf := LinearMap.congr_fun (f.comm a) (e.symm y)
      simp only [LinearMap.comp_apply] at hf
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [he, hf, he])⟩
    exact ⟨⟨g, hom_ext_apply fun x => e.symm_apply_apply x, hom_ext_apply fun y => he y⟩⟩

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {X Y : FDRep k U} (e : X ≅ Y) :
    Module.finrank k X = Module.finrank k Y :=
  LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective e.hom.toLinearMap ((isIso_iff_bijective e.hom).1 inferInstance))

/-- Every object is a left module over the algebra, finite-dimensional over the field, with
`a • x = ρ(a) x`. -/
theorem exists_module_smul_eq (X : FDRep k U) :
    ∃ (_ : Module U X), IsScalarTower k U X ∧ Module.Finite k X ∧
      ∀ (a : U) (x : X), a • x = X.ρ a x := by
  let _ : Module U X := Module.compHom X X.ρ.toRingHom
  refine ⟨inferInstance, ⟨fun c a x => ?_⟩, inferInstance, fun a x => rfl⟩
  change X.ρ (c • a) x = c • X.ρ a x
  rw [map_smul, LinearMap.smul_apply]

/-- Every left module over the algebra that is finite-dimensional over the field, in any
universe, is the space of an object, up to a linear isomorphism that carries the action to the
scalar multiplication. -/
theorem exists_of_module (V : Type w) [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Module U V] [IsScalarTower k U V] :
    ∃ X : FDRep k U, ∃ e : X ≃ₗ[k] V, ∀ (a : U) (x : X), e (X.ρ a x) = a • e x :=
  let ⟨M, e, h⟩ := Hopf.FDRep.Sanity.exists_of_module_universe (k := k) (A := U) V
  ⟨ofHopf M, e, h⟩

/-- A space of infinite dimension is not an object: the polynomials over a field `k` are not
the space of a representation of the algebra `k`. -/
theorem not_exists_polynomial (k : Type u) [Field k] :
    ¬ ∃ X : FDRep k k, Nonempty (X ≃ₗ[k] Polynomial k) := by
  rintro ⟨X, ⟨e⟩⟩
  exact Polynomial.not_finite (Module.Finite.equiv e)

/-- The identity of `ℚ` is not a morphism between the representations of the polynomial algebra
`ℚ[X]` on `ℚ` in which `X` acts as multiplication by `2` and by `3`. -/
theorem id_not_hom_aeval :
    ¬ ∃ F : (FDRep.mk ℚ (Polynomial.aeval (LinearMap.mulLeft ℚ (2 : ℚ))) :
          FDRep ℚ (Polynomial ℚ)) ⟶
        (FDRep.mk ℚ (Polynomial.aeval (LinearMap.mulLeft ℚ (3 : ℚ))) : FDRep ℚ (Polynomial ℚ)),
      F.toLinearMap = LinearMap.id := by
  rintro ⟨F, hF⟩
  have h := LinearMap.congr_fun (F.comm Polynomial.X) (1 : ℚ)
  rw [hF] at h
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Polynomial.aeval_X,
    LinearMap.mulLeft_apply] at h
  norm_num at h

end Category

section Monoid

variable {k G : Type u} [Field k] [Monoid G]

/-- Over the monoid algebra `k[G]` the objects are the finite-dimensional representations of the
monoid `G`: the action of every object is the linear extension of exactly one representation of
`G` on its space. -/
theorem existsUnique_representation (X : FDRep k (MonoidAlgebra k G)) :
    ∃! ρ : Representation k G X, X.ρ = ρ.asAlgebraHom :=
  Hopf.FDRep.Sanity.existsUnique_representation (toHopf X)

end Monoid

/-! ### Examples over the Laurent polynomials -/

section Laurent

open LaurentPolynomial

/-- The unit `2` of `ℚ`. -/
abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The one-dimensional representation of `ℚ[T;T⁻¹]` in which `T` acts by the unit `c`. -/
noncomputable abbrev chi (c : ℚˣ) : FDRep ℚ ℚ[T;T⁻¹] where
  carrier := ℚ
  ρ := (Algebra.lmul ℚ ℚ).comp (Hopf.Laurent.evalUnit c)

/-- In the representation `chi c` the monomial `T n` acts as multiplication by `c ^ n`. -/
theorem chi_ρ_T (c : ℚˣ) (n : ℤ) (x : ℚ) : (chi c).ρ (T n) x = ((c ^ n : ℚˣ) : ℚ) * x := by
  change (Algebra.lmul ℚ ℚ (Hopf.Laurent.evalUnit c (T n))) x = _
  rw [Hopf.Laurent.evalUnit_T]
  rfl

/-- The sum of the characters `T ↦ 2` and `T ↦ 1/2` on `ℚ²`: the fundamental representation of
quantum `𝔰𝔩₂` at `q = 2`, restricted to the Laurent polynomials in `K`. -/
noncomputable abbrev chiSum : FDRep ℚ ℚ[T;T⁻¹] := (chi two).prod (chi two⁻¹)

/-- In the sum an element `a` sends `(x, y)` to `(a x, a y)`. -/
theorem chiSum_ρ_apply (a : ℚ[T;T⁻¹]) (x y : ℚ) :
    chiSum.ρ a (x, y) = ((chi two).ρ a x, (chi two⁻¹).ρ a y) := rfl

/-- In the sum the variable `T` sends `(x, y)` to `(2 x, y / 2)`. -/
theorem chiSum_ρ_T (x y : ℚ) : chiSum.ρ (T 1) (x, y) = (2 * x, y / 2) := by
  rw [chiSum_ρ_apply, chi_ρ_T, chi_ρ_T]
  refine Prod.ext ?_ ?_
  · simp
  · simp [div_eq_inv_mul]

/-- The inclusion of the first line into the sum is a morphism of representations. -/
noncomputable def inclFirst : chi two ⟶ chiSum :=
  ⟨LinearMap.inl ℚ ℚ ℚ, fun a => LinearMap.ext fun _ =>
    Prod.ext rfl (map_zero ((chi two⁻¹).ρ a)).symm⟩

/-- The inclusion of the first line sends `x` to `(x, 0)`; it is not zero. -/
theorem inclFirst_apply (x : ℚ) : inclFirst.toLinearMap x = (x, 0) := rfl

/-- The flip `(x, y) ↦ (y, x)` of the sum is linear, but it is not a morphism: it does not
commute with the action of `T`. -/
theorem swap_not_hom :
    ¬ ∃ F : chiSum ⟶ chiSum, F.toLinearMap = (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap := by
  rintro ⟨F, hF⟩
  have h := LinearMap.congr_fun (F.comm (T 1)) ((1, 0) : ℚ × ℚ)
  rw [hF] at h
  have e1 : chiSum.ρ (T 1) ((1 : ℚ), (0 : ℚ)) = ((2 : ℚ) * 1, (0 : ℚ) / 2) := chiSum_ρ_T 1 0
  have e2 : chiSum.ρ (T 1) ((0 : ℚ), (1 : ℚ)) = ((2 : ℚ) * 0, (1 : ℚ) / 2) := chiSum_ρ_T 0 1
  have h1 : (LinearEquiv.prodComm ℚ ℚ ℚ) (chiSum.ρ (T 1) ((1 : ℚ), (0 : ℚ))) =
      ((0 : ℚ) / 2, (2 : ℚ) * 1) := congrArg (LinearEquiv.prodComm ℚ ℚ ℚ) e1
  have h' : ((0 : ℚ) / 2, (2 : ℚ) * 1) = ((2 : ℚ) * 0, (1 : ℚ) / 2) := h1.symm.trans (h.trans e2)
  have h2 := congrArg Prod.snd h'
  norm_num at h2

/-- A morphism between two different characters is zero. -/
theorem hom_chi_eq_zero {c d : ℚˣ} (hcd : c ≠ d) (F : chi c ⟶ chi d) : F.toLinearMap = 0 := by
  have h := LinearMap.congr_fun (F.comm (T 1)) (1 : ℚ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chi_ρ_T, chi_ρ_T, zpow_one, zpow_one,
    mul_one] at h
  have h1 : F.toLinearMap ((c : ℚ) • (1 : ℚ)) = (d : ℚ) * F.toLinearMap (1 : ℚ) := by
    rw [smul_eq_mul, mul_one]
    exact h
  rw [map_smul, smul_eq_mul] at h1
  have h2 : F.toLinearMap (1 : ℚ) = 0 := by
    have h3 : ((c : ℚ) - (d : ℚ)) * F.toLinearMap (1 : ℚ) = 0 := by
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (Units.ext (sub_eq_zero.1 h4)) hcd
    · exact h4
  refine LinearMap.ext_ring ?_
  rw [h2, LinearMap.zero_apply]

end Laurent

/-! ### Pivotal elements -/

section Pivotal

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Agreement with `Hopf.IsPivotalElem`: the pivotal elements are the elements with that
property. -/
theorem exists_val_eq_iff_isPivotalElem (a : U) :
    (∃ g : PivotalElement k U, g.val = a) ↔ Hopf.IsPivotalElem k a :=
  ⟨fun ⟨g, hg⟩ => hg ▸ ⟨g.isGroupLikeElem, g.antipode_antipode⟩,
    fun h => ⟨⟨a, h.isGroupLikeElem, h.antipode_antipode⟩, rfl⟩⟩

/-- The definition in the words of the source: the pivotal elements are the units `g` with
`Δ(g) = g ⊗ g`, `ε(g) = 1` and `S²(x) = g x g⁻¹` for every `x`. -/
theorem exists_val_eq_iff (a : Uˣ) :
    (∃ g : PivotalElement k U, g.val = a) ↔
      (Coalgebra.comul (R := k) (a : U) = (a : U) ⊗ₜ[k] (a : U) ∧
        Coalgebra.counit (R := k) (a : U) = 1) ∧
      ∀ x : U, antipode k (antipode k x) = a * x * ↑a⁻¹ := by
  rw [exists_val_eq_iff_isPivotalElem, Hopf.isPivotalElem_units_iff]
  exact and_congr_left fun _ =>
    ⟨fun h => ⟨h.comul_eq_tmul_self, h.counit_eq_one⟩, fun h => ⟨h.2, h.1⟩⟩

/-- A pivotal element is invertible, and its inverse is its antipode. -/
theorem val_mul_antipode_val (g : PivotalElement k U) :
    g.val * antipode k g.val = 1 ∧ antipode k g.val * g.val = 1 ∧ IsUnit g.val :=
  ⟨g.isGroupLikeElem.mul_antipode_cancel, g.isGroupLikeElem.antipode_mul_cancel,
    ⟨⟨g.val, antipode k g.val, g.isGroupLikeElem.mul_antipode_cancel,
      g.isGroupLikeElem.antipode_mul_cancel⟩, rfl⟩⟩

/-- A pivotal element is determined by its underlying element. -/
theorem ext_val {g h : PivotalElement k U} (e : g.val = h.val) : g = h := by
  cases g
  cases h
  cases e
  rfl

/-- The unit is pivotal exactly when the antipode is an involution. -/
theorem exists_val_eq_one_iff :
    (∃ g : PivotalElement k U, g.val = 1) ↔ ∀ x : U, antipode k (antipode k x) = x :=
  (exists_val_eq_iff_isPivotalElem 1).trans Hopf.isPivotalElem_one_iff

/-- In a group algebra a group element is pivotal exactly when it is central. -/
theorem exists_val_eq_of_iff {G : Type*} [Group G] (g : G) :
    (∃ p : PivotalElement k (MonoidAlgebra k G), p.val = MonoidAlgebra.of k G g) ↔
      ∀ h : G, g * h = h * g :=
  (exists_val_eq_iff_isPivotalElem _).trans (Hopf.isPivotalElem_of_iff g)

end Pivotal

section PivotalExamples

open LaurentPolynomial QuantumGroup

/-- In the field `ℚ`, a Hopf algebra over itself, only `1` is pivotal; in particular `-1` is
not, although conjugation by it is the square of the antipode. -/
theorem exists_val_eq_self_iff (r : ℚ) : (∃ g : PivotalElement ℚ ℚ, g.val = r) ↔ r = 1 :=
  (exists_val_eq_iff_isPivotalElem r).trans
    (Hopf.QuantumTrace.Sanity.isPivotalElem_self_iff r)

/-- In the Laurent polynomials every monomial `T n` is pivotal. -/
noncomputable def pivotalT (n : ℤ) : PivotalElement ℚ ℚ[T;T⁻¹] :=
  ⟨T n, Hopf.Laurent.isGroupLikeElem_T n, Hopf.Laurent.antipode_antipode_eq_conj n⟩

/-- The pivotal element `T` of the Laurent polynomials: it is group-like, its antipode is `T⁻¹`,
the square of the antipode is the identity, which is conjugation by `T`, and `T ≠ 1`. -/
theorem pivotalT_one :
    (pivotalT 1).val = T 1 ∧
      Coalgebra.comul (R := ℚ) (T 1 : ℚ[T;T⁻¹]) = (T 1 : ℚ[T;T⁻¹]) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]) ∧
      antipode ℚ (T 1 : ℚ[T;T⁻¹]) = T (-1) ∧
      (∀ p : ℚ[T;T⁻¹], antipode ℚ (antipode ℚ p) = p) ∧
      (∀ p : ℚ[T;T⁻¹], T 1 * p * T (-1) = p) ∧ (T 1 : ℚ[T;T⁻¹]) ≠ 1 := by
  refine ⟨rfl, (Hopf.Laurent.isGroupLikeElem_T 1).comul_eq_tmul_self,
    LaurentPolynomial.antipode_T 1, Hopf.Laurent.antipode_antipode, fun p => ?_, fun h => ?_⟩
  · rw [mul_comm, ← mul_assoc, ← LaurentPolynomial.T_add]
    simp
  · have h1 := congrArg (Hopf.Laurent.evalUnit two) h
    rw [Hopf.Laurent.evalUnit_T, map_one] at h1
    norm_num [two] at h1

/-- In Sweedler's four-dimensional Hopf algebra, whose antipode is not an involution, the
generator `g` is the only pivotal element. -/
theorem exists_val_eq_sweedler_iff (h : Hopf.Sweedler ℚ) :
    (∃ g : PivotalElement ℚ (Hopf.Sweedler ℚ), g.val = h) ↔ h = Hopf.Sweedler.g :=
  (exists_val_eq_iff_isPivotalElem h).trans
    (Hopf.QuantumTrace.Sanity.isPivotalElem_sweedler_iff h)

/-- In Sweedler's Hopf algebra conjugation by `-g` is the square of the antipode, but `-g` is not
pivotal: it is not group-like. -/
theorem not_exists_val_eq_sweedler_neg_g :
    (∀ a : Hopf.Sweedler ℚ, antipode ℚ (antipode ℚ a) =
        -Hopf.Sweedler.g * a * antipode ℚ (-Hopf.Sweedler.g : Hopf.Sweedler ℚ)) ∧
      ¬ ∃ g : PivotalElement ℚ (Hopf.Sweedler ℚ), g.val = -Hopf.Sweedler.g :=
  ⟨Hopf.QuantumTrace.Sanity.antipode_antipode_sweedler_neg_g, fun h =>
    Hopf.QuantumTrace.Sanity.not_isPivotalElem_sweedler_neg_g
      ((exists_val_eq_iff_isPivotalElem _).1 h)⟩

/-- In quantum `𝔰𝔩₂` over `ℚ` at `q = 2` the generator `K` is pivotal. -/
theorem exists_val_eq_uq_K :
    ∃ g : PivotalElement ℚ (Uq ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))),
      g.val = Uq.K ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) :=
  (exists_val_eq_iff_isPivotalElem _).2
    (Hopf.QuantumTrace.Sanity.isPivotalElem_uq_K_root _ (CartanDatum.typeA 1))

/-- The direction of the conjugation matters: in quantum `𝔰𝔩₂` over `ℚ` at `q = 2` the inverse of
`K` is group-like, but it is not pivotal. -/
theorem not_exists_val_eq_uq_K_neg :
    ¬ ∃ g : PivotalElement ℚ (Uq ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 1))),
      g.val = Uq.K ℚ (Units.mk0 (2 : ℚ) two_ne_zero) (RootDatum.rootLattice (CartanDatum.typeA 1))
        (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) := fun h =>
  Hopf.QuantumTrace.Sanity.not_isPivotalElem_uq_sl2_K_neg
    ((exists_val_eq_iff_isPivotalElem _).1 h)

/-- In the group algebra of the symmetric group on three letters a transposition is group-like
but not pivotal. -/
theorem not_exists_val_eq_swap :
    ¬ ∃ g : PivotalElement ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
      g.val = MonoidAlgebra.of ℚ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) := fun h =>
  Hopf.QuantumTrace.Sanity.not_isPivotalElem_monoidAlgebra_swap
    ((exists_val_eq_iff_isPivotalElem _).1 h)

end PivotalExamples

/-! ### The quantum trace -/

section Trace

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (g : PivotalElement k U)

/-- Agreement with `Hopf.quantumTraceB`: the two quantum traces of the library are the same. -/
theorem quantumTrace_eq_quantumTraceB {X : FDRep k U} (f : X ⟶ X) :
    FDRep.quantumTrace g f = Hopf.quantumTraceB X.ρ g.val f.toLinearMap := rfl

/-- The action of `g` may be composed on either side: `Tr(ρ(g) ∘ f) = Tr(f ∘ ρ(g))`. -/
theorem quantumTrace_eq_trace_comp {X : FDRep k U} (f : X ⟶ X) :
    FDRep.quantumTrace g f = LinearMap.trace k X (f.toLinearMap ∘ₗ X.ρ g.val) :=
  Hopf.QuantumTrace.Sanity.quantumTrace_eq_trace_comp X.ρ g.val f.toLinearMap

open scoped MonoidalCategory in
/-- Agreement with `TensorCat.ribbonTrace`. For a ribbon element `v` of `R` the balancing element
`u v⁻¹` is pivotal, and the ribbon category of representations, braided by `R` and twisted by
`v⁻¹`, has as ribbon trace of an endomorphism its quantum trace at this element. -/
theorem exists_ribbonTrace_eq_quantumTrace {R : U ⊗[k] U} {v : U}
    (hv : Hopf.IsRibbonElement k R v) :
    ∃ (g : PivotalElement k U) (B : BraidedCategory (Hopf.FDRep k U))
      (θ : 𝟭 (Hopf.FDRep k U) ≅ 𝟭 (Hopf.FDRep k U)),
      g.val = Hopf.balancingElement k R v ∧ @TensorCat.IsRibbon (Hopf.FDRep k U) _ _ B _ θ ∧
      (∀ M N : Hopf.FDRep k U, (B.braiding M N).hom.1 =
        (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ Hopf.extTensorRep M.ρ N.ρ R) ∧
      ∀ (X : FDRep k U) (f : X ⟶ X),
        @TensorCat.ribbonTrace (Hopf.FDRep k U) _ _ B _ θ _ (toHopfFunctor.map f) =
          FDRep.quantumTrace g f • 𝟙 (𝟙_ (Hopf.FDRep k U)) := by
  obtain ⟨B, θ, hβ, -, hr, htr, -⟩ :=
    Hopf.exists_braidedCategory_isRibbon_of_isRibbonElement hv
  exact ⟨⟨_, hv.isPivotalElem_balancingElement.isGroupLikeElem,
      hv.isPivotalElem_balancingElement.antipode_antipode⟩, B, θ, rfl, hr, hβ,
    fun X f => htr (toHopf X) (toHopfFunctor.map f)⟩

/-- The quantum trace is cyclic: `tr_q(h ∘ f) = tr_q(f ∘ h)` for morphisms `f : X → Y` and
`h : Y → X`. -/
theorem quantumTrace_comp_comm {X Y : FDRep k U} (f : X ⟶ Y) (h : Y ⟶ X) :
    FDRep.quantumTrace g (f ≫ h) = FDRep.quantumTrace g (h ≫ f) :=
  Hopf.QuantumTrace.Sanity.quantumTrace_comp_comm X.ρ Y.ρ g.val f.toLinearMap h.toLinearMap
    (f.comm g.val)

/-- Isomorphic endomorphisms have the same quantum trace. -/
theorem quantumTrace_conj {X Y : FDRep k U} (e : X ≅ Y) (f : X ⟶ X) :
    FDRep.quantumTrace g (e.inv ≫ f ≫ e.hom) = FDRep.quantumTrace g f := by
  rw [quantumTrace_comp_comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The quantum trace is multiplicative on tensor products: `tr_q(f ⊗ h) = tr_q(f) tr_q(h)`. -/
theorem quantumTrace_tensorHom {X Y : FDRep k U} (f : X ⟶ X) (h : Y ⟶ Y) :
    FDRep.quantumTrace g (FDRep.tensorHom f h) =
      FDRep.quantumTrace g f * FDRep.quantumTrace g h :=
  Hopf.quantumTrace_tensorRep X.ρ Y.ρ g.isGroupLikeElem f.toLinearMap h.toLinearMap

/-- At the pivotal element `1` the quantum trace is the ordinary trace. -/
theorem quantumTrace_of_val_eq_one (h1 : g.val = 1) {X : FDRep k U} (f : X ⟶ X) :
    FDRep.quantumTrace g f = LinearMap.trace k X f.toLinearMap := by
  rw [quantumTrace_eq_quantumTraceB, h1]
  exact Hopf.QuantumTrace.Sanity.quantumTrace_one_eq_trace X.ρ f.toLinearMap

/-- On a trivial representation, where the algebra acts through the counit, the quantum trace
is the ordinary trace. -/
theorem quantumTrace_trivial (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : FDRep.trivial (U := U) V ⟶ FDRep.trivial V) :
    FDRep.quantumTrace g f = LinearMap.trace k V f.toLinearMap := by
  have h : (FDRep.trivial (k := k) (U := U) V).ρ g.val = LinearMap.id := by
    change Algebra.ofId k (Module.End k V) (Coalgebra.counit (R := k) g.val) = _
    rw [g.isGroupLikeElem.counit_eq_one, map_one]
    rfl
  rw [FDRep.quantumTrace, h]
  rfl

end Trace

section TraceExamples

open LaurentPolynomial

/-- On the character `T ↦ c` the quantum trace at `T n` of a morphism `f` is `c ^ n` times
`f 1`. -/
theorem quantumTrace_chi (c : ℚˣ) (n : ℤ) (f : chi c ⟶ chi c) :
    FDRep.quantumTrace (pivotalT n) f = ((c ^ n : ℚˣ) : ℚ) * f.toLinearMap (1 : ℚ) := by
  have h : (chi c).ρ (T n) ∘ₗ f.toLinearMap =
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (((c ^ n : ℚˣ) : ℚ) * f.toLinearMap (1 : ℚ)) := by
    refine LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, chi_ρ_T]
    simp
  rw [FDRep.quantumTrace]
  change LinearMap.trace ℚ ℚ ((chi c).ρ (T n) ∘ₗ f.toLinearMap) = _
  rw [h, LinearMap.trace_smulRight]
  simp

/-- The character `T ↦ 2` has quantum dimension `2` at the pivotal element `T`, and not `1`. -/
theorem quantumTrace_id_evalUnit :
    FDRep.quantumTrace (PivotalElement.mk (T 1 : ℚ[T;T⁻¹]) (Hopf.Laurent.isGroupLikeElem_T 1)
        (Hopf.Laurent.antipode_antipode_eq_conj 1))
      (𝟙 (FDRep.mk ℚ ((Algebra.lmul ℚ ℚ).comp
        (Hopf.Laurent.evalUnit (Units.mk0 (2 : ℚ) two_ne_zero))))) = 2 := by
  refine (quantumTrace_chi two 1 (𝟙 (chi two))).trans ?_
  change ((two ^ (1 : ℤ) : ℚˣ) : ℚ) * (1 : ℚ) = 2
  rw [zpow_one, mul_one]
  rfl

/-- The sum of the characters `T ↦ 2` and `T ↦ 1/2` has dimension `2` and quantum dimension
`2 + 1/2` at the pivotal element `T`: the quantum integer `[2]` at `q = 2`. -/
theorem quantumTrace_id_chiSum :
    Module.finrank ℚ chiSum = 2 ∧ FDRep.quantumTrace (pivotalT 1) (𝟙 chiSum) = 5 / 2 := by
  refine ⟨(Module.finrank_prod (R := ℚ) (M := ℚ) (M' := ℚ)).trans (by simp), ?_⟩
  have h1 : LinearMap.trace ℚ ℚ ((chi two).ρ (T 1)) = 2 := by
    refine (quantumTrace_chi two 1 (𝟙 (chi two))).trans ?_
    change ((two ^ (1 : ℤ) : ℚˣ) : ℚ) * (1 : ℚ) = 2
    rw [zpow_one, mul_one]
    rfl
  have h2 : LinearMap.trace ℚ ℚ ((chi two⁻¹).ρ (T 1)) = 2⁻¹ := by
    refine (quantumTrace_chi two⁻¹ 1 (𝟙 (chi two⁻¹))).trans ?_
    change ((two⁻¹ ^ (1 : ℤ) : ℚˣ) : ℚ) * (1 : ℚ) = 2⁻¹
    rw [zpow_one, mul_one]
    rfl
  have h3 : FDRep.quantumTrace (pivotalT 1) (𝟙 chiSum) =
      LinearMap.trace ℚ (ℚ × ℚ) (((chi two).ρ (T 1)).prodMap ((chi two⁻¹).ρ (T 1))) := rfl
  rw [h3, LinearMap.trace_prodMap', h1, h2]
  norm_num

/-- The two-dimensional indecomposable representation of Sweedler's Hopf algebra, in which `g`
acts by `diag(1, -1)` and `x` by the elementary matrix `E₁₂`. -/
noncomputable abbrev sweedlerRep : FDRep ℚ (Hopf.Sweedler ℚ) := ⟨Fin 2 → ℚ, Hopf.Sweedler.rep⟩

/-- The pivotal element `g` of Sweedler's Hopf algebra. -/
noncomputable def sweedlerG : PivotalElement ℚ (Hopf.Sweedler ℚ) :=
  ⟨Hopf.Sweedler.g, Hopf.Sweedler.isGroupLikeElem_g, Hopf.Sweedler.antipode_antipode_eq_conj⟩

/-- The two-dimensional representation of Sweedler's Hopf algebra has dimension `2`, and every
endomorphism of it has quantum trace `0` at the pivotal element `g`; so its quantum dimension
is `0`. -/
theorem quantumTrace_sweedlerRep (f : sweedlerRep ⟶ sweedlerRep) :
    Module.finrank ℚ sweedlerRep = 2 ∧ FDRep.quantumTrace sweedlerG f = 0 := by
  refine ⟨by simp, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℚ, f.toLinearMap = Matrix.toLin' M :=
    ⟨_, (Matrix.toLin'_toMatrix' _).symm⟩
  have h : f.toLinearMap (Hopf.Sweedler.rep Hopf.Sweedler.x ![0, 1]) =
      Hopf.Sweedler.rep Hopf.Sweedler.x (f.toLinearMap ![0, 1]) :=
    LinearMap.congr_fun (f.comm Hopf.Sweedler.x) ![0, 1]
  rw [Hopf.Sweedler.rep_apply, Hopf.Sweedler.rep_apply, Hopf.Sweedler.repMatrix_x, hM,
    Matrix.toLin'_apply, Matrix.toLin'_apply] at h
  have h0 := congrFun h 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  rw [quantumTrace_eq_quantumTraceB, hM]
  exact (Hopf.QuantumTrace.Sanity.quantumTrace_sweedler_rep_g M).trans (by rw [h0, sub_self])

/-- The quantum dimension is the quantum trace of the identity: the trace of the action of the
pivotal element. -/
theorem quantumDimension_eq_trace {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (g : PivotalElement k U) (X : FDRep k U) :
    FDRep.quantumTrace g (𝟙 X) = LinearMap.trace k X (X.ρ g.val) :=
  rfl

/-- The quantum dimensions of the examples: `5/2` for the sum of the characters `T ↦ 2` and
`T ↦ 1/2` at `T`, and `0` for the two-dimensional representation of Sweedler's Hopf algebra at
`g`. -/
theorem quantumDimension_examples :
    FDRep.quantumTrace (pivotalT 1) (𝟙 chiSum) = 5 / 2 ∧
      FDRep.quantumTrace sweedlerG (𝟙 sweedlerRep) = 0 :=
  ⟨quantumTrace_id_chiSum.2, (quantumTrace_sweedlerRep (𝟙 sweedlerRep)).2⟩

end TraceExamples

/-! ### The classes of representations -/

/-- The sum of two classes is the class of the direct sum, their product the class of the tensor
product, and `1` is the class of the trivial representation on `k`; a class determines the
underlying space up to linear isomorphism. -/
theorem classOf_operations (k : Type u) (U : Type v) [Field k] [Ring U] [HopfAlgebra k U]
    (X Y : FDRep k U) :
    FDRep.classOf (X.prod Y) = FDRep.classOf X + FDRep.classOf Y ∧
      FDRep.classOf (X.tensor Y) = FDRep.classOf X * FDRep.classOf Y ∧
      FDRep.classOf (FDRep.trivial (k := k) (U := U) k) = 1 ∧
      (FDRep.classOf X = FDRep.classOf Y → Module.finrank k X = Module.finrank k Y) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  obtain ⟨e⟩ := FDRep.classOf_eq_classOf_iff.1 h
  exact LinearEquiv.finrank_eq
    { e.hom.toLinearMap with
      invFun := e.inv.toLinearMap
      left_inv := fun v => LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) v
      right_inv := fun v => LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.inv_hom_id) v }

end HopfAlgebra.RepresentationSanity
