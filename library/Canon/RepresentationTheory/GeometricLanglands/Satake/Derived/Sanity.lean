import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.FibreSum
import Canon.RepresentationTheory.GeometricLanglands.Satake.Derived
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace SatakeDerivedSanity

/-- The unit representation `ℚ` of the trivial group, in the role of a line `𝔤`. -/
abbrev lineRep : Rep.{0} ℚ PUnit.{1} := 𝟙_ _

/-- The complex with `ℚ` in every degree and zero differential. -/
def constComplex : CochainComplex (Rep.{0} ℚ PUnit.{1}) ℤ where
  X _ := 𝟙_ _
  d _ _ := 0

/-- For one-dimensional `𝔤`, the double coaction `M^a → 𝔤 ⊗ M^b → (𝔤 ⊗ 𝔤) ⊗ M^c` vanishes: the
generator `ξ` of `Sym(𝔤^*[1])` has odd degree, so `ξ² = 0` (a polynomial generator would not).
Catalogue: rt-def-derived-satake-category. -/
theorem coact_coact_eq_zero (M : ShiftedSymModule lineRep) (a b c : ℤ) :
    M.coact a b ≫ lineRep ◁ M.coact b c ≫ (α_ lineRep lineRep _).inv = 0 := by
  have h := M.coact_coact a b c
  have hβ : 𝟙 (lineRep ⊗ lineRep) - (β_ lineRep lineRep).hom = 0 := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, sub_self]
  have : IsIso (cokernel.π (𝟙 (lineRep ⊗ lineRep) - (β_ lineRep lineRep).hom)) := by
    rw [hβ]; infer_instance
  simp only [← Category.assoc] at h
  exact (cancel_mono _).1 (h.trans (zero_comp).symm)

/-- `constComplex` with the zero coaction. -/
def constModule : ShiftedSymModule lineRep where
  complex := constComplex
  coact _ _ := 0
  shape _ _ _ := rfl
  coact_d _ _ := by simp
  coact_coact _ _ _ := by simp

/-- Coherence needs bounded cohomology: `ℚ` in every degree with zero differential (each
`H^n = ℚ` finite-dimensional) is not coherent.
Catalogue: rt-def-derived-satake-category. -/
theorem not_isCoherent_constModule : ¬ ShiftedSymModule.IsCoherent constModule := by
  rintro ⟨-, N, hN⟩
  have hz := hN ((N + 1 : ℕ) : ℤ) (by rw [Nat.abs_cast]; exact_mod_cast Nat.lt_succ_self N)
  have := constComplex.isIso_iCycles (i := ((N + 1 : ℕ) : ℤ)) (j := ((N + 1 : ℕ) : ℤ) + 1)
    (hj := by simp) (h := rfl)
  have := constComplex.isIso_homologyπ (i := ((N + 1 : ℕ) : ℤ) - 1) (j := ((N + 1 : ℕ) : ℤ))
    (hi := by simp) (h := rfl)
  have e : 𝟙_ (Rep.{0} ℚ PUnit.{1}) ≅ constComplex.homology ((N + 1 : ℕ) : ℤ) :=
    (asIso (constComplex.iCycles ((N + 1 : ℕ) : ℤ))).symm ≪≫
      asIso (constComplex.homologyπ ((N + 1 : ℕ) : ℤ))
  have h1 : Subsingleton ℚ := (Rep.isZero_iff ℚ PUnit.{1} _).mp ((hz : IsZero _).of_iso e)
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The underlying complex of a `Sym(𝔤^*[1])`-module, as a functor. -/
@[simps]
def forgetComplex {𝒱 : Type*} [Category 𝒱] [Abelian 𝒱] [MonoidalCategory 𝒱]
    [SymmetricCategory 𝒱] [MonoidalPreadditive 𝒱] (𝔤 : 𝒱) :
    ShiftedSymModule 𝔤 ⥤ CochainComplex 𝒱 ℤ where
  obj M := M.complex
  map f := f.hom

/-- The localisation functor `Q` sends quasi-isomorphisms of coherent modules to isomorphisms of
the derived Satake category.
Catalogue: rt-def-derived-satake-category. -/
theorem isIso_Q_map_of_quasiIso {𝒱 : Type*} [Category 𝒱] [Abelian 𝒱] [MonoidalCategory 𝒱]
    [SymmetricCategory 𝒱] [MonoidalPreadditive 𝒱] {𝔤 : 𝒱}
    {M N : (ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).FullSubcategory} (f : M ⟶ N)
    (hf : QuasiIso ((ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).ι.map f).hom) :
    IsIso ((DerivedSatakeCategory.Q 𝔤).map f) :=
  MorphismProperty.Q_inverts _ _ hf

/-- The cohomology `H^n` of the underlying complex descends along `Q` to the derived Satake
category.
Catalogue: rt-def-derived-satake-category. -/
theorem homology_descends {𝒱 : Type*} [Category 𝒱] [Abelian 𝒱] [MonoidalCategory 𝒱]
    [SymmetricCategory 𝒱] [MonoidalPreadditive 𝒱] (𝔤 : 𝒱) (n : ℤ) :
    ∃ F : DerivedSatakeCategory 𝔤 ⥤ 𝒱, DerivedSatakeCategory.Q 𝔤 ⋙ F =
      (ShiftedSymModule.IsCoherent (𝔤 := 𝔤)).ι ⋙ forgetComplex 𝔤 ⋙
        HomologicalComplex.homologyFunctor 𝒱 _ n :=
  ⟨Localization.Construction.lift _ fun _ _ _ (hf : QuasiIso _) =>
      (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hf.quasiIsoAt n),
    Localization.Construction.fac _ _⟩

/-- The trivial representation `ℚ^m` of the trivial group. -/
abbrev trivRep (m : ℕ) : Rep.{0} ℚ PUnit.{1} := Rep.trivial ℚ PUnit (Fin m → ℚ)

/-- The map `ℚ^m → ℚ^n`, `v ↦ (Σₐ vₐ, …, Σₐ vₐ)`. -/
def sumMap (m n : ℕ) : trivRep m ⟶ trivRep n :=
  Rep.ofHom ⟨LinearMap.pi fun _ => ∑ a, LinearMap.proj a, fun _ => rfl⟩

/-- The complex with `ℚ^(r n)` in degree `n` and zero differential. -/
def rankComplex (r : ℤ → ℕ) : CochainComplex (Rep.{0} ℚ PUnit.{1}) ℤ where
  X n := trivRep (r n)
  d _ _ := 0

/-- With zero differential, `H^n` is the degree-`n` term. -/
def rankComplexHomologyIso (r : ℤ → ℕ) (n : ℤ) : (rankComplex r).homology n ≅ trivRep (r n) :=
  ((rankComplex r).isoHomologyπ (n - 1) n (by simp) rfl).symm ≪≫
    (rankComplex r).iCyclesIso n (n + 1) (by simp) rfl

/-- `ℚ^0` is a zero object. -/
theorem isZero_trivRep_zero : IsZero (trivRep 0) :=
  (Rep.isZero_iff ℚ PUnit.{1} _).2 inferInstance

/-- A zero object is its own dual. -/
@[instance_reducible]
def exactPairingOfIsZero {Z : Rep.{0} ℚ PUnit.{1}} (hZ : IsZero Z) : ExactPairing Z Z where
  coevaluation' := 0
  evaluation' := 0
  coevaluation_evaluation' := (hZ.of_iso (λ_ Z)).eq_of_tgt _ _
  evaluation_coevaluation' := (hZ.of_iso (ρ_ Z)).eq_of_tgt _ _

/-- `ℚ^m` is dualizable for `m ≤ 1`. -/
@[instance_reducible]
def hasRightDualTrivRep : (m : ℕ) → m ≤ 1 → HasRightDual (trivRep m)
  | 0, _ => @HasRightDual.mk _ _ _ _ _ (exactPairingOfIsZero isZero_trivRep_zero)
  | 1, _ => @HasRightDual.mk _ _ _ _ (𝟙_ _) (exactPairingCongrLeft (X' := 𝟙_ _) (Y := 𝟙_ _)
      ((Rep.trivialFunctor ℚ PUnit.{1}).mapIso (LinearEquiv.funUnique (Fin 1) ℚ ℚ).toModuleIso))
  | _ + 2, h => absurd h (by omega)

/-- A module on `rankComplex r` with `r ≤ 1`, supported in `[-1, 1]`, is coherent. -/
theorem isCoherent_of_rankComplex (M : ShiftedSymModule lineRep) (r : ℤ → ℕ)
    (hM : M.complex = rankComplex r) (hr : ∀ n, r n ≤ 1) (hs : ∀ n : ℤ, 1 < |n| → r n = 0) :
    ShiftedSymModule.IsCoherent M := by
  let e (n : ℤ) : M.complex.homology n ≅ trivRep (r n) :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (eqToIso hM) ≪≫ rankComplexHomologyIso r n
  refine ⟨fun n => ⟨?_⟩, 1, fun n hn => ?_⟩
  · have := hasRightDualTrivRep (r n) (hr n)
    exact @HasRightDual.mk _ _ _ _ (trivRep (r n))ᘁ (exactPairingCongrLeft (e n))
  · have h0 := hs n (by exact_mod_cast hn)
    exact (h0 ▸ isZero_trivRep_zero).of_iso (e n)

/-- The rank of `Λ(ξ)` in degree `n` (`1` in degrees `0` and `-1`). -/
def extRank (n : ℤ) : ℕ := if n = 0 ∨ n = -1 then 1 else 0

/-- The structure sheaf `O = Sym(𝔤^*[1]) = Λ(ξ)` of `𝔤[-1]` for the line `𝔤`: `ℚ·1` in
degree `0`, `ℚ·ξ` in degree `-1`, coaction `1 ↦ e ⊗ ξ`. -/
def structureSheaf : ShiftedSymModule lineRep where
  complex := rankComplex extRank
  coact j i := if j = 0 ∧ i = -1 then sumMap _ _ ≫ (λ_ _).inv else 0
  shape j i h := if_neg (by rintro ⟨rfl, rfl⟩; exact h (by norm_num))
  coact_d _ _ := by simp [rankComplex]; exact neg_zero.symm
  coact_coact a b c := by
    by_cases h1 : a = 0 ∧ b = -1
    · have h2 : ¬ (b = 0 ∧ c = -1) := by omega
      simp [h2]
    · simp [h1]

/-- The zero module (zero complex, zero coaction). -/
def zeroModule : ShiftedSymModule lineRep where
  complex := rankComplex 0
  coact _ _ := 0
  shape _ _ _ := rfl
  coact_d _ _ := by rw [comp_zero, zero_comp, neg_zero]
  coact_coact _ _ _ := by simp

/-- `Λ(ξ)` is coherent. -/
theorem isCoherent_structureSheaf : ShiftedSymModule.IsCoherent structureSheaf :=
  isCoherent_of_rankComplex _ extRank rfl (fun n => by unfold extRank; split_ifs <;> omega)
    fun n hn => by
      unfold extRank
      rw [if_neg]
      rintro (rfl | rfl) <;> simp at hn

/-- The zero module is coherent. -/
theorem isCoherent_zeroModule : ShiftedSymModule.IsCoherent zeroModule :=
  isCoherent_of_rankComplex _ 0 rfl (fun _ => Nat.zero_le 1) fun _ _ => rfl

/-- `H^0` descends along `Q`, so the structure sheaf `Λ(ξ)` (`H^0 = ℚ`) and the zero module are not
isomorphic in the derived Satake category (the localisation does not collapse everything).
Catalogue: rt-def-derived-satake-category. -/
theorem isEmpty_Q_structureSheaf_iso_zeroModule :
    IsEmpty ((DerivedSatakeCategory.Q lineRep).obj ⟨structureSheaf, isCoherent_structureSheaf⟩ ≅
      (DerivedSatakeCategory.Q lineRep).obj ⟨zeroModule, isCoherent_zeroModule⟩) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨F, hF⟩ := homology_descends lineRep 0
  have e' : (rankComplex extRank).homology 0 ≅ (rankComplex 0).homology 0 :=
    eqToIso (Functor.congr_obj hF ⟨structureSheaf, isCoherent_structureSheaf⟩).symm ≪≫
      F.mapIso e ≪≫ eqToIso (Functor.congr_obj hF ⟨zeroModule, isCoherent_zeroModule⟩)
  have hz : IsZero (trivRep 1) :=
    (isZero_trivRep_zero.of_iso (rankComplexHomologyIso 0 0)).of_iso
      ((rankComplexHomologyIso extRank 0).symm ≪≫ e')
  have : Subsingleton (Fin 1 → ℚ) := (Rep.isZero_iff ℚ PUnit.{1} _).mp hz
  exact zero_ne_one (congrFun (Subsingleton.elim (0 : Fin 1 → ℚ) 1) 0)

/-- On `Γ = ℚˣ` with `χ = id`, `2` acts on `t⁻¹` by `1/2`: `γ · tⁿ = χ(γ)ⁿ tⁿ`, the regular
representation `(g·f)(x) = f(xg)` of `𝔾_m`, not its dual.
Catalogue: rt-def-algebra-object-module-category. -/
theorem gmRegular_two_T_neg_one :
    (Rep.gmRegular (MonoidHom.id ℚˣ)).ρ (Units.mk0 2 two_ne_zero) (LaurentPolynomial.T (-1)) =
      (1 / 2 : ℚ) • LaurentPolynomial.T (-1) := by
  change AddMonoidAlgebra.lift ℚ _ ℤ (Rep.gmWeight (MonoidHom.id ℚˣ) (Units.mk0 2 two_ne_zero))
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  change (((Units.mk0 (2 : ℚ) two_ne_zero) ^ (-1 : ℤ) : ℚˣ) : ℚ) • LaurentPolynomial.T (-1) = _
  simp

/-- The multiplication of `B` is that of `k[t, t⁻¹]`: `t · t⁻¹ = 1`.
Catalogue: rt-def-algebra-object-module-category. -/
theorem gmRegular_mul_T_one_T_neg_one (χ : ℚˣ →* ℚˣ) :
    (MonObj.mul : Rep.gmRegular χ ⊗ Rep.gmRegular χ ⟶ _).hom
      (LaurentPolynomial.T 1 ⊗ₜ[ℚ] LaurentPolynomial.T (-1)) = 1 := by
  change LinearMap.mul' ℚ _ (LaurentPolynomial.T 1 ⊗ₜ[ℚ] LaurentPolynomial.T (-1)) = 1
  rw [LinearMap.mul'_apply, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- Degenerate case: for `χ` trivial every `γ` acts by the identity on `k[t, t⁻¹]`.
Catalogue: rt-def-algebra-object-module-category. -/
theorem gmRegularRep_one {k : Type} [Field k] {Γ : Type} [Group Γ] (γ : Γ) :
    Rep.gmRegularRep (1 : Γ →* kˣ) γ = LinearMap.id :=
  congrArg AlgHom.toLinearMap (AddMonoidAlgebra.algHom_ext (φ₂ := AlgHom.id k _) (fun n => by
    change AddMonoidAlgebra.lift k _ ℤ (Rep.gmWeight 1 γ) (AddMonoidAlgebra.single n 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    change (((1 : Γ →* kˣ) γ ^ n : kˣ) : k) • LaurentPolynomial.T n = _
    rw [MonoidHom.one_apply, one_zpow, Units.val_one, one_smul]
    rfl) (Subsingleton.elim _ _))

/-- An additive monoid `M` as an additive monoid object of `Type`. -/
instance addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

open ComplementaryLemmas.ShriekSheaf

/-- The function-level model of a sheaf formalism on `Type`; the compactifiable maps are
those with finite fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))
  compactifiable := finiteFibres
  compactifiable_comp := finiteFibres_comp
  compactifiable_baseChange := finiteFibres_baseChange
  compactifiable_section hs _ := finiteFibres_section hs
  pushShriekComp hf hg := ⟨Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_comp hf hg p.as.2)))⟩
  pushShriekShift _ _ := ⟨Discrete.natIso fun _ => Iso.refl _⟩
  baseChange sq _ := ⟨Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => fibreSum_baseChange sq p.as.2 y)))⟩
  projectionRight hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_mul hf p.1.as.2 p.2.as.2)))) fun _ => Subsingleton.elim _ _⟩
  projectionLeft hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (fibreSum_mul_left hf p.2.as.2 p.1.as.2)))) fun _ => Subsingleton.elim _ _⟩

/-- The skyscraper `δ_a` in degree `0`. -/
def delta {X : Type} [DecidableEq X] (a : X) : model.D X :=
  (⟨(1, fun x => if x = a then 1 else 0)⟩ : Discrete _)

/-- `δ_a ⋆ δ_b = δ_{a+b}` (the convolution uses the group law of `A`).
Catalogue: rt-con-convolution-2. -/
theorem convolution_delta_delta {M : Type} [AddMonoid M] [DecidableEq M]
    (hM : model.compactifiable (AddMonObj.add : (M ⊗ M : Type) ⟶ M)) (a b : M) :
    (model.convolution M hM).obj (delta a, delta b) = delta (a + b) := by
  classical
  refine Discrete.ext (Prod.ext (mul_one (1 : Multiplicative ℤ)) (funext fun z => ?_))
  show ∑ᶠ p ∈ {p : M × M | p.1 + p.2 = z},
      (if p.1 = a then (1 : ℚ) else 0) * (if p.2 = b then 1 else 0) = if z = a + b then 1 else 0
  rw [finsum_mem_def, finsum_eq_single _ (a, b)]
  · by_cases h : a + b = z
    · subst h
      simp only [mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq, Set.indicator_of_mem,
        ↓reduceIte]
    · have h' : z ≠ a + b := fun h' => h h'.symm
      simp only [mul_ite, mul_one, mul_zero, Set.mem_ofPred_eq, h, not_false_eq_true,
        Set.indicator_of_notMem, h', ↓reduceIte]
  · rintro ⟨x, y⟩ hxy
    by_cases hx : x = a
    · subst hx
      have hy : y ≠ b := fun hy => hxy (by rw [hy])
      simp only [mul_ite, mul_one, mul_zero, Set.indicator_apply, Set.mem_ofPred_eq, hy,
        ↓reduceIte, ite_self]
    · simp only [mul_ite, mul_one, mul_zero, Set.indicator_apply, Set.mem_ofPred_eq, hx,
        ↓reduceIte, ite_self]

/-- The unit of `⋆` is the skyscraper `δ₀ = 0_! ℚ_ℓ`, not the constant sheaf.
Catalogue: rt-con-convolution-2. -/
theorem convolutionUnit_model {M : Type} [AddMonoid M] [DecidableEq M] :
    model.convolutionUnit M = delta (0 : M) := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  show ∑ᶠ x ∈ {x : PUnit | (0 : M) = y}, (1 : ℚ) = if y = 0 then 1 else 0
  rw [finsum_mem_def, finsum_eq_single _ PUnit.unit fun x hx => absurd (Subsingleton.elim x _) hx]
  by_cases h : y = 0
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The zero trace functions form a `⋆`-ideal (`0 ⋆ L = K ⋆ 0 = 0`).
Catalogue: rt-con-convolution-2. -/
theorem isConvolutionIdeal_zero {M : Type} [AddMonoid M]
    (hM : model.compactifiable (AddMonObj.add : (M ⊗ M : Type) ⟶ M)) :
    model.IsConvolutionIdeal M hM (fun K => K.as.2 = 0) := by
  rintro K L (h | h) <;>
    (show (fun z => ∑ᶠ p ∈ {p : M × M | p.1 + p.2 = z}, K.as.2 p.1 * L.as.2 p.2) = 0
     funext z
     simp [h])

/-- The addition of `ℤ/2` is compactifiable in the model. -/
theorem compactifiable_add_zmod_two :
    model.compactifiable (AddMonObj.add : (ZMod 2 ⊗ ZMod 2 : Type) ⟶ ZMod 2) :=
  have : Finite (ZMod 2) := inferInstanceAs (Finite (Fin 2))
  have : Finite (ZMod 2 ⊗ ZMod 2 : Type) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
  fun _ => Set.toFinite _

/-- `{δ₀}` is closed under `⋆` but is not a `⋆`-ideal: `δ₁ ⋆ δ₀ = δ₁` on `ℤ/2`.
Catalogue: rt-con-convolution-2. -/
theorem not_isConvolutionIdeal_delta_zero :
    ¬ model.IsConvolutionIdeal (ZMod 2) compactifiable_add_zmod_two (fun K => K = delta 0) := by
  intro h
  have h1 := h (delta 1) (delta 0) (Or.inr rfl)
  rw [convolution_delta_delta, add_zero] at h1
  have := congrFun (congrArg (fun K : model.D (ZMod 2) => K.as.2) h1) 1
  revert this
  decide

/-- In every formalism, `ι(μ_{K,L}) ≫ ε_{K ⋆ L} = ε_K ⋆ ε_L`: `μ` is the transpose of `ε_K ⋆ ε_L`.
Catalogue: rt-con-convolution-2. -/
theorem rightLaxMu_comp_counit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) (A : C) [AddMonObj A]
    (hA : F.compactifiable (AddMonObj.add : A ⊗ A ⟶ A)) {P : ObjectProperty (F.D A)}
    (hP : F.IsConvolutionIdeal A hA P) {R : F.D A ⥤ P.FullSubcategory} (adj : P.ι ⊣ R)
    (K L : F.D A) :
    P.ι.map (hP.rightLaxMu adj K L) ≫ adj.counit.app _ =
      (F.convolution A hA).map (Prod.mkHom (adj.counit.app K) (adj.counit.app L)) :=
  (adj.homEquiv_counit (g := hP.rightLaxMu adj K L)).symm.trans
    ((adj.homEquiv _ _).symm_apply_apply _)

/-- At `I = ⊤` the completion `Ô` is zero, so no lift exists once `End(𝟭 𝒟) ≠ 0`.
Catalogue: rt-con-construction-functor-diag-d-b-d. -/
theorem isEmpty_adicLift_top {R : Type} [CommRing R] {𝒞 𝒞' 𝒟 : Type*} [Category 𝒞]
    [Category 𝒞'] [Category 𝒟] [Preadditive 𝒞'] [Preadditive 𝒟] [Nontrivial (End (𝟭 𝒟))]
    (res : 𝒞 ⥤ 𝒞') (Φ : 𝒞 ⥤ 𝒟) (a : AdicCompletion (⊤ : Ideal R) R →+* End (𝟭 𝒞'))
    (m : R →+* End (𝟭 𝒟)) : IsEmpty (Functor.AdicLift (⊤ : Ideal R) res Φ a m) := by
  refine ⟨fun L => one_ne_zero (α := End (𝟭 𝒟)) ?_⟩
  have h : (1 : AdicCompletion (⊤ : Ideal R) R) = 0 := AdicCompletion.ext fun n => by
    have : Subsingleton (R ⧸ ((⊤ : Ideal R) ^ n • (⊤ : Submodule R R))) := by
      rw [Submodule.Quotient.subsingleton_iff, Ideal.top_pow, Submodule.top_smul]
    exact Subsingleton.elim _ _
  rw [← map_one L.monodromy, h, map_zero]

/-- At `I = ⊥` (`Ô = R`) every action is pro-unipotent and `𝟭` lifts itself.
Catalogue: rt-con-construction-functor-diag-d-b-d. -/
theorem nonempty_adicLift_bot {R : Type} [CommRing R] {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟]
    (m : R →+* End (𝟭 𝒟)) :
    Nonempty (Functor.AdicLift (⊥ : Ideal R) (𝟭 𝒟) (𝟭 𝒟) (m.comp ((RingEquiv.quotientBot
      R).toRingHom.comp (AdicCompletion.evalOneₐ (⊥ : Ideal R)).toRingHom)) m) :=
  ⟨{ monodromy := m.comp ((RingEquiv.quotientBot R).toRingHom.comp
        (AdicCompletion.evalOneₐ (⊥ : Ideal R)).toRingHom)
     monodromy_comp := RingHom.ext fun _ => rfl
     lift := 𝟭 𝒟
     iso := Iso.refl _
     map_app := fun _ _ => rfl }⟩

end SatakeDerivedSanity

