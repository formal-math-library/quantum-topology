import Canon.RepresentationTheory.GeometricLanglands.Unramified.HeckeCategory
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Group.Arithmetic

universe w v₁ u₁

noncomputable section

open CategoryTheory Limits MeasureTheory Polynomial
open scoped InnerProductSpace ComplexOrder TensorProduct

namespace CategoryTheory.BottSamelsonDatum

open MonoidalCategory

/-- The empty direct sum is zero. -/
lemma isZero_biproduct_fin_zero {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    [HasFiniteBiproducts D] (f : Fin 0 → D) : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← biproduct.total]; simp)

variable {B : Type*} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasBinaryBiproducts D] [Linear ℂ D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] [HasFiniteBiproducts D] (P : BottSamelsonDatum B D ℂ)

/-- The objects isomorphic to a finite sum `⊕ᵢ E_{wᵢ}[kᵢ]` of shifted Bott–Samelson
objects; `heckeCategory P` is its retract closure. -/
def bsSums : ObjectProperty D := fun M => ∃ (n : ℕ) (w : Fin n → List B) (k : Fin n → ℤ),
  Nonempty (M ≅ ⨁ fun i => (P.bottSamelson (w i))⟦k i⟧)

lemma bsSums_of_iso {M N : D} (e : M ≅ N) (h : P.bsSums N) : P.bsSums M := by
  obtain ⟨n, w, k, ⟨e'⟩⟩ := h
  exact ⟨n, w, k, ⟨e ≪≫ e'⟩⟩

/-- A finite sum of objects of `ParityBS` (each `≅ E_w[k]`) lies in `bsSums`. -/
lemma bsSums_of_iso_biproduct {n : ℕ} (X : Fin n → D) (hX : ∀ i, P.parityBS (X i)) {M : D}
    (e : M ≅ ⨁ X) : P.bsSums M := by
  choose w k e' using hX
  exact ⟨n, w, k, ⟨e ≪≫ biproduct.mapIso fun i => (e' i).some⟩⟩

/-- `bsSums` is closed under finite direct sums. -/
lemma bsSums_biproduct {m : ℕ} (X : Fin m → D) (hX : ∀ i, P.bsSums (X i)) :
    P.bsSums (⨁ X) := by
  choose n w k e using hX
  let G : (Σ i, Fin (n i)) → D := fun p => (P.bottSamelson (w p.1 p.2))⟦k p.1 p.2⟧
  exact ⟨_, fun t => w (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2,
    fun t => k (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2,
    ⟨biproduct.mapIso (fun i => (e i).some) ≪≫
      biproductBiproductIso (fun i => Fin (n i)) (fun i j => G ⟨i, j⟩) ≪≫
      biproduct.whiskerEquiv finSigmaFinEquiv fun p =>
        eqToIso (congrArg G (finSigmaFinEquiv.symm_apply_apply p))⟩⟩

/-- `bsSums` is closed under `⋆`, since `⋆` distributes over finite sums and `ParityBS`
is closed under `⋆`. -/
lemma bsSums_tensor {M N : D} (hM : P.bsSums M) (hN : P.bsSums N) : P.bsSums (M ⊗ N) := by
  obtain ⟨m, v, a, ⟨e⟩⟩ := hM
  obtain ⟨n, w, b, ⟨f⟩⟩ := hN
  let X : Fin m → D := fun i => (P.bottSamelson (v i))⟦a i⟧
  let Y : Fin n → D := fun j => (P.bottSamelson (w j))⟦b j⟧
  refine P.bsSums_of_iso ((e ⊗ᵢ f) ≪≫ rightDistributor X (⨁ Y) ≪≫
    biproduct.mapIso fun i => leftDistributor (X i) Y) (P.bsSums_biproduct _ fun i => ?_)
  exact P.bsSums_of_iso_biproduct _ (fun j => ObjectProperty.prop_tensor
    (P₁ := P.parityBS) (P₂ := P.parityBS) ⟨v i, a i, ⟨Iso.refl _⟩⟩ ⟨w j, b j, ⟨Iso.refl _⟩⟩)
    (Iso.refl _)

lemma bsSums_unit : P.bsSums (𝟙_ D) :=
  P.bsSums_of_iso_biproduct (fun _ : Fin 1 => 𝟙_ D) (fun _ => P.parityBS.prop_unit)
    (biproductUniqueIso fun _ : Fin 1 => 𝟙_ D).symm

/-- A shift is an equivalence, so it preserves the finite sum `⊕ᵢ E_{wᵢ}[kᵢ]`, and
`(E_w[k])[n] ≅ E_w[k + n]`. -/
lemma bsSums_shift {M : D} (hM : P.bsSums M) (n : ℤ) : P.bsSums (M⟦n⟧) := by
  obtain ⟨m, w, k, ⟨e⟩⟩ := hM
  have : PreservesBiproduct (fun i => (P.bottSamelson (w i))⟦k i⟧) (shiftFunctor D n) :=
    preservesBiproduct_of_preservesProduct _
  exact ⟨m, w, fun i => k i + n, ⟨(shiftFunctor D n).mapIso e ≪≫
    (shiftFunctor D n).mapBiproduct _ ≪≫
    biproduct.mapIso fun i => ((shiftFunctorAdd D (k i) n).app (P.bottSamelson (w i))).symm⟩⟩

/-- `(⨁ f) ⊞ (⨁ g) ≅ ⨁ (f ⊔ g)`, indexed by `Fin m ⊕ Fin n`. -/
def biprodBiproductIso {m n : ℕ} (f : Fin m → D) (g : Fin n → D) :
    (⨁ f) ⊞ (⨁ g) ≅ ⨁ (Sum.rec f g : Fin m ⊕ Fin n → D) where
  hom := biprod.desc (biproduct.desc fun i => biproduct.ι (Sum.rec f g : Fin m ⊕ Fin n → D)
      (Sum.inl i))
    (biproduct.desc fun j => biproduct.ι (Sum.rec f g : Fin m ⊕ Fin n → D) (Sum.inr j))
  inv := biproduct.desc (f := (Sum.rec f g : Fin m ⊕ Fin n → D))
    (Sum.rec (fun i => biproduct.ι f i ≫ biprod.inl) fun j => biproduct.ι g j ≫ biprod.inr)
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro i <;> simp
  inv_hom_id := by
    apply biproduct.hom_ext'
    rintro (i | j) <;> simp

lemma bsSums_biprod {M N : D} (hM : P.bsSums M) (hN : P.bsSums N) : P.bsSums (M ⊞ N) := by
  obtain ⟨m, w, k, ⟨e⟩⟩ := hM
  obtain ⟨n, w', k', ⟨e'⟩⟩ := hN
  refine ⟨m + n, fun i => Sum.elim w w' (finSumFinEquiv.symm i),
    fun i => Sum.elim k k' (finSumFinEquiv.symm i), ⟨biprod.mapIso e e' ≪≫
      biprodBiproductIso _ _ ≪≫ biproduct.whiskerEquiv finSumFinEquiv fun j => eqToIso ?_⟩⟩
  simp only [Equiv.symm_apply_apply]
  rcases j with j | j <;> rfl

/-- Retracts are compatible with `⊗`. -/
def retractTensor {X X' Y Y' : D} (r : Retract X X') (s : Retract Y Y') :
    Retract (X ⊗ Y) (X' ⊗ Y') where
  i := r.i ⊗ₘ s.i
  r := r.r ⊗ₘ s.r

/-- Retracts are compatible with `⊞`. -/
def retractBiprod {X X' Y Y' : D} (r : Retract X X') (s : Retract Y Y') :
    Retract (X ⊞ Y) (X' ⊞ Y') where
  i := biprod.map r.i s.i
  r := biprod.map r.r s.r

/-- Every Bott–Samelson object `E_w` lies in the Hecke category. -/
theorem bottSamelson_mem_heckeCategory (w : List B) : P.heckeCategory (P.bottSamelson w) :=
  ObjectProperty.prop_retractClosure ⟨1, fun _ => w, fun _ => 0,
    ⟨((shiftFunctorZero D ℤ).app _).symm ≪≫
      (biproductUniqueIso fun _ : Fin 1 => (P.bottSamelson w)⟦(0 : ℤ)⟧).symm⟩⟩ (Retract.refl _)

/-- Every shift `E_w[k]` of a Bott–Samelson object lies in the Hecke category. -/
theorem shift_mem_heckeCategory (w : List B) (k : ℤ) :
    P.heckeCategory ((P.bottSamelson w)⟦k⟧) :=
  ObjectProperty.prop_retractClosure ⟨1, fun _ => w, fun _ => k,
    ⟨(biproductUniqueIso fun _ : Fin 1 => (P.bottSamelson w)⟦k⟧).symm⟩⟩ (Retract.refl _)

/-- The zero object (a retract of the empty sum) lies in the Hecke category. -/
theorem mem_heckeCategory_of_isZero {M : D} (hM : IsZero M) : P.heckeCategory M :=
  ObjectProperty.prop_retractClosure ⟨0, Fin.elim0, Fin.elim0, ⟨Iso.refl _⟩⟩
    (hM.retract (⨁ fun i : Fin 0 => (P.bottSamelson (Fin.elim0 i))⟦(Fin.elim0 i : ℤ)⟧))

/-- With no simple reflections (`B` empty) `E_∅ = 𝟙` is the only Bott–Samelson object, so every
object of the Hecke category is a retract of a finite sum of shifts of the unit. -/
theorem retract_of_mem_heckeCategory_of_isEmpty [IsEmpty B] {M : D}
    (hM : P.heckeCategory M) :
    ∃ (n : ℕ) (k : Fin n → ℤ), Nonempty (Retract M (⨁ fun i => (𝟙_ D)⟦k i⟧)) := by
  obtain ⟨M', ⟨n, w, k, ⟨e⟩⟩, ⟨r⟩⟩ := hM
  have hw : ∀ i, P.bottSamelson (w i) = 𝟙_ D := fun i => by
    rcases h : w i with _ | ⟨b, _⟩
    · rfl
    · exact isEmptyElim b
  exact ⟨n, k, ⟨r.trans (Retract.ofIso (e ≪≫
    biproduct.mapIso fun i => eqToIso (by rw [hw i])))⟩⟩

/-- With `B` empty every object of the category `HeckeCategory P` is a retract of a finite sum
of shifts of the unit. -/
theorem retract_obj_of_isEmpty [IsEmpty B] (M : P.HeckeCategory) :
    ∃ (n : ℕ) (k : Fin n → ℤ), Nonempty (Retract M.obj (⨁ fun i => (𝟙_ D)⟦k i⟧)) :=
  P.retract_of_mem_heckeCategory_of_isEmpty M.property

/-- The Hecke category is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_heckeCategory :
    P.heckeCategory.IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨M', h, ⟨r⟩⟩ => ⟨M', h, ⟨(Retract.ofIso e.symm).trans r⟩⟩⟩

/-- The Hecke category is closed under shifts: `M` a retract of `⊕ᵢ E_{wᵢ}[kᵢ]` makes `M[n]` a
retract of `⊕ᵢ E_{wᵢ}[kᵢ + n]`. -/
theorem shift_mem_heckeCategory_of_mem {M : D} (hM : P.heckeCategory M) (n : ℤ) :
    P.heckeCategory (M⟦n⟧) := by
  obtain ⟨M', hM', ⟨r⟩⟩ := hM
  exact ObjectProperty.prop_retractClosure (P.bsSums_shift hM' n) (r.map (shiftFunctor D n))

/-- The Hecke category is closed under binary direct sums. -/
theorem biprod_mem_heckeCategory {M N : D} (hM : P.heckeCategory M)
    (hN : P.heckeCategory N) : P.heckeCategory (M ⊞ N) := by
  obtain ⟨M', hM', ⟨r⟩⟩ := hM
  obtain ⟨N', hN', ⟨s⟩⟩ := hN
  exact ObjectProperty.prop_retractClosure (P.bsSums_biprod hM' hN') (retractBiprod r s)

/-- Characterisation 3: the Hecke category is monoidal under `⋆`. It contains the unit
`𝟙 = E_∅`, and `⋆` of two summands of sums of shifted `E_w` is a summand of a sum of shifted
`E_v ⋆ E_w ≅ E_{vw}` (`ParityBS` is monoidal and `⋆` is additive). -/
theorem isMonoidal_heckeCategory : P.heckeCategory.IsMonoidal where
  prop_unit := ObjectProperty.prop_retractClosure P.bsSums_unit (Retract.refl _)
  prop_tensor := by
    rintro M N ⟨M', hM', ⟨r⟩⟩ ⟨N', hN', ⟨s⟩⟩
    exact ObjectProperty.prop_retractClosure (P.bsSums_tensor hM' hN') (retractTensor r s)

end CategoryTheory.BottSamelsonDatum

namespace LieAlgebra

open FormalAffineKacMoody

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
  {𝔥 : LieSubalgebra ℂ 𝔤} [𝔥.IsCartanSubalgebra]
  {hκ : (kacMoodyForm ℂ 𝔤).lieInvariant 𝔤} {hκs : (kacMoodyForm ℂ 𝔤).IsSymm}
  {K : ProAlgebraicDatum ℂ (FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs)}
  {Z : Type*} [CommRing Z] [Algebra ℂ Z]
  {ζ : Z ≃+* CatCenter (ModuleCat.Smooth.{w} (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K)}
  {χ : Z →ₐ[ℂ] ℂ}

/-- An unramified category contains a non-zero `(ĝ_c, G[[t]])` Harish-Chandra module: an object
of `ĝ_c-mod^{G[[t]]}` (`ModuleCat.harishChandra`) that is not zero. -/
theorem exists_harishChandra_of_isUnramifiedCategory
    (h : IsUnramifiedCategory.{w} 𝔥 hκ hκs K ζ χ) :
    ∃ M, ModuleCat.harishChandra.{w} (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K M ∧ ¬ IsZero M := by
  obtain ⟨-, -, -, -, -, X, hX, hnz⟩ := h
  exact ⟨X.obj, hX.2, fun h0 =>
    hnz (IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X h0)⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A vector on which `x ∈ L` acts by the integer `n` is multiplied by `n` by `j x ∈ U`. -/
theorem smul_eq_zsmul_of_lieAct {k L U : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Ring U]
    [Algebra k U] {j : L →ₗ⁅k⁆ U} {M : ModuleCat.{w} U} {x : L} {n : ℤ}
    {v : (ModuleCat.restrictScalars (algebraMap k U)).obj M}
    (h : ComplementaryLemmas.lieAct j M x v = (n : k) • v) :
    j x • (show M from v) = n • (show M from v) :=
  h.trans ((congrArg (fun c : U => c • (show M from v)) (map_intCast (algebraMap k U) n)).trans
    (Int.cast_smul_eq_zsmul U n (show M from v)))

/-- In an unramified category there is a module with a non-zero vector on which every coroot acts by
an integer, as the action of the constant loops comes from an action of the group. -/
theorem exists_integral_weight_of_isUnramifiedCategory
    (h : IsUnramifiedCategory.{w} 𝔥 hκ hκs K ζ χ) :
    ∃ (M : ModuleCat.Smooth.{w} (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K) (v : M.obj), v ≠ 0 ∧
      ∀ α : LieModule.Weight ℂ 𝔥 𝔤, ∃ n : ℤ, ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs
        (ofProd _ (1 ⊗ₜ (IsKilling.coroot α : 𝔤), 0)) • v = n • v := by
  obtain ⟨-, -, -, ht, hw, X, hX, hnz⟩ := h
  by_contra! hc
  refine hnz (IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X ?_)
  have hbot : (⨆ μ ∈ K.weights, ⨅ x : K.torus, ((ComplementaryLemmas.lieAct
      (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) X.obj) x).eigenspace (μ x)) = ⊥ := by
    refine iSup₂_eq_bot.2 fun μ hμ => (Submodule.eq_bot_iff _).2 fun v hv => ?_
    by_contra hv0
    obtain ⟨α, hα⟩ := hc X v hv0
    have hm : (ofProd _ (1 ⊗ₜ (IsKilling.coroot α : 𝔤), 0) :
        FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) ∈ K.torus :=
      ht.symm.subset ⟨_, (IsKilling.coroot α).2, rfl⟩
    obtain ⟨n, hn⟩ := (hw μ).1 hμ α ⟨_, hm⟩ rfl
    refine hα n ?_
    have h1 := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv ⟨_, hm⟩)
    rw [hn] at h1
    exact smul_eq_zsmul_of_lieAct h1
  have hs := (Submodule.subsingleton_iff ℂ).mp (subsingleton_of_bot_eq_top
    (hbot.symm.trans hX.2.2.2.2))
  have : Subsingleton X.obj := hs
  exact ModuleCat.isZero_of_subsingleton X.obj

/-- `K` is pinned to the `G[[t]]` datum: a datum whose `Lie K⁰` is not `t𝔤[[t]]` (the Iwahori
datum, `Lie I⁰ = 𝔫 ⊕ t𝔤[[t]]`, the tamely ramified condition) never gives an unramified category,
whatever its modules. -/
theorem not_isUnramifiedCategory_of_nil_ne
    (hK : (K.nil : Set (FormalAffineKacMoody ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs)) ≠
      (fun u => ofProd _ (u, 0)) '' FormalLoopAlgebra.congruence ℂ 𝔤 1) :
    ¬ IsUnramifiedCategory.{w} 𝔥 hκ hκs K ζ χ :=
  fun h => hK h.2.1

omit [IsKilling ℂ 𝔤] in
/-- The points of `Spec Z(ĝ_c-mod)` are separated: for `χ ≠ χ'` no non-zero object of
`ĝ_c-mod^{G[[t]]}` lies over both (some `χ(z) - χ'(z) ≠ 0` would act on it both invertibly and by
`0`), so a witness of `IsUnramifiedCategory` at `χ` is not one at `χ'`. -/
theorem isZero_of_harishChandraAt_of_ne {χ' : Z →ₐ[ℂ] ℂ} (hχ : χ ≠ χ')
    {X : ModuleCat.Smooth.{w} (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K}
    (h : ModuleCat.harishChandraAt (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K ζ.toRingHom χ X)
    (h' : ModuleCat.harishChandraAt (ofLie ℂ 𝔤 (kacMoodyForm ℂ 𝔤) hκ hκs) K ζ.toRingHom χ' X) :
    IsZero X := by
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ χ' z := by
    by_contra! hc
    exact hχ (AlgHom.ext hc)
  have hd : χ z - χ' z ≠ 0 := sub_ne_zero.2 hz
  set u := ζ (algebraMap ℂ Z (χ z - χ' z))
  have hu : IsUnit u := ((IsUnit.mk0 _ hd).map (algebraMap ℂ Z)).map ζ
  have h0 : u.app X = 0 := by
    have e := (h.1 z).symm.trans (h'.1 z)
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at e
    simp only [u, map_sub, CatCenter.app_sub, e, sub_self]
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨v, hv⟩ := hu
  have h1 := congrArg (fun y : CatCenter _ => y.app X) v.inv_mul
  simp only [CatCenter.mul_app, hv, h0] at h1
  exact h1.symm

end LieAlgebra

instance : MeasurableSingletonClass ℤˣ :=
  ⟨fun u => MeasurableSpace.measurableSet_comap.2
    ⟨{(u : ℤ)}, measurableSet_singleton _, Set.ext fun v => by simp [Units.ext_iff]⟩⟩

/-- The sign character `ℤˣ → GL₁(ℂ)`. -/
def heckeSignRep : ℤˣ →* (ℂ →L[ℂ] ℂ) where
  toFun u := ((u : ℤ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

/-- At a point mass `δ_g`, on a Hilbert space `E`, `T v = f(g) ω(s g) v`. This uses that `E` is
complete: on an incomplete `E` the Bochner integral, hence `T v`, would be the junk value `0`. -/
theorem metaplecticHecke_dirac_apply {H Mp E : Type*} [Group H] [Group Mp] [MeasurableSpace H]
    [MeasurableSingletonClass H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (s : H →* Mp) (ω : Mp →* (E →L[ℂ] E)) (g : H) (f : H → ℂ) (v : E) :
    s.metaplecticHecke ω (Measure.dirac g) f v = f g • ω (s g) v := by
  simp [MonoidHom.metaplecticHecke, integral_dirac]

lemma metaplecticHecke_dirac (s : ℤˣ →* ℤˣ) (g : ℤˣ) :
    s.metaplecticHecke heckeSignRep (Measure.dirac g) (fun _ => 1) (1 : ℂ) = ((s g : ℤ) : ℂ) := by
  simp [MonoidHom.metaplecticHecke, integral_dirac, heckeSignRep]

/-- The trivial splitting of `{±1} → 1` is positive: `⟨T δ, δ⟩ = ⟨δ, δ⟩ = 1 ≥ 0`. -/
theorem isPositiveSplitting_one :
    (1 : ℤˣ →* ℤˣ).IsPositiveSplitting (1 : ℤˣ →* Unit) 1 heckeSignRep (Measure.dirac (-1)) 1
      (fun (_ : Unit) _ => 1) :=
  ⟨MonoidHom.ext fun _ => rfl, fun _ => Integrable.of_finite,
    fun _ => by simp [metaplecticHecke_dirac]⟩

/-- The identity splitting is not positive: `T δ = ω(-1) δ = -δ`, `⟨T δ, δ⟩ = -1`. -/
theorem not_isPositiveSplitting_id :
    ¬ (MonoidHom.id ℤˣ).IsPositiveSplitting (1 : ℤˣ →* Unit) 1 heckeSignRep (Measure.dirac (-1)) 1
      (fun (_ : Unit) _ => 1) := fun h => by
  have := h.2.2 ()
  simp [metaplecticHecke_dirac] at this
  exact absurd (Complex.le_def.1 this).1 (by norm_num)

/-- A homomorphism that does not lift `ι` is not a splitting, however positive. -/
theorem not_isPositiveSplitting_of_not_lift :
    ¬ (MonoidHom.id ℤˣ).IsPositiveSplitting (MonoidHom.id ℤˣ) 1 heckeSignRep (Measure.dirac 1) 1
      (fun (_ : Unit) _ => 1) := fun h => by
  have := DFunLike.congr_fun h.1 (-1)
  simp at this

/-- Against the infinite measure `∞ • δ₁` the integrand `h ↦ ω(s h) δ` is not integrable, so the
Bochner integral `T δ` is the junk value `0` and `⟨T δ, δ⟩ = 0 ≥ 0`; the splitting is nonetheless
not positive, since `T δ` is undefined. -/
theorem not_isPositiveSplitting_of_not_integrable :
    ¬ (1 : ℤˣ →* ℤˣ).IsPositiveSplitting (1 : ℤˣ →* Unit) 1 heckeSignRep
      ((⊤ : ENNReal) • Measure.dirac 1) 1 (fun (_ : Unit) _ => 1) := fun h => by
  have hi := (h.2.1 ()).2
  simp [HasFiniteIntegral, heckeSignRep] at hi

/-- `X∂` multiplies `monomial n a` by `n`. -/
lemma monomial_mem_eigenspace (n : ℕ) (a : ℂ) : monomial n a ∈ Module.End.eigenspace
    ((X : ℂ[X]) • derivative' : Derivation ℂ ℂ[X] ℂ[X]).toLinearMap ((n : ℤ) : ℂ) := by
  rw [Module.End.mem_eigenspace_iff]
  change X * derivative (monomial n a) = _
  rw [derivative_monomial, smul_monomial, smul_eq_mul]
  cases n with
  | zero => simp
  | succ m => rw [X_mul_monomial, Nat.add_sub_cancel]; congr 1; push_cast; ring

/-- An `X∂`-eigenvector `p` of eigenvalue `c` satisfies `k pₖ = c pₖ`. -/
lemma coeff_of_mem_eigenspace {p : ℂ[X]} {c : ℂ} (hp : p ∈ Module.End.eigenspace
    ((X : ℂ[X]) • derivative' : Derivation ℂ ℂ[X] ℂ[X]).toLinearMap c) (k : ℕ) :
    (k : ℂ) * p.coeff k = c * p.coeff k := by
  rw [Module.End.mem_eigenspace_iff] at hp
  have hp' : X * derivative p = c • p := hp
  have h := congrArg (coeff · k) hp'
  simp only [coeff_smul, smul_eq_mul] at h
  cases k with
  | zero => rw [coeff_X_mul_zero] at h; simp [← h]
  | succ j => rw [coeff_X_mul, coeff_derivative] at h; push_cast; linear_combination h

/-- `ℂ[X]` with `X` of `L₀`-degree one: `L₋₁ = X²∂`, `L₀ = X∂`, `L₁ = ∂` (helper, a
counterexample to (71), not a model). With `L_n = X^(1-n)∂` this is `ℂ[t⁻¹]` (`X = t⁻¹`) with the
Möbius `𝔰𝔩₂`: not the coordinate ring `ℂ[[t]]` of the disc, and not an `Aut O`-algebra (`L₂`
would need `X⁻¹∂`). The model is `quadAutO` below. -/
def polyAutO : AutOAlgebra ℂ[X] where
  lMinusOne := (X ^ 2 : ℂ[X]) • derivative'
  lZero := (X : ℂ[X]) • derivative'
  lOne := derivative'
  lie_lZero_lMinusOne := by ext : 1; simp [Derivation.commutator_apply]; ring
  lie_lZero_lOne := by ext; simp [Derivation.commutator_apply]
  lie_lOne_lMinusOne := by ext; simp [Derivation.commutator_apply, smul_eq_C_mul]
  iSup_eigenspace := eq_top_iff.2 fun p _ => Polynomial.induction_on' p
    (fun _ _ hp hq => Submodule.add_mem _ hp hq)
    (fun n a => Submodule.mem_iSup_of_mem (n : ℤ) (monomial_mem_eigenspace n a))
  eigenspace_le_span_one n hn p hp := by
    have hk : ∀ j : ℕ, p.coeff (j + 1) = 0 := fun j => by
      have h := coeff_of_mem_eigenspace hp (j + 1)
      have hne : ((j + 1 : ℕ) : ℂ) - (n : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        simp at this
        linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      exact (mul_eq_zero.1 (by linear_combination h :
        (((j + 1 : ℕ) : ℂ) - n) * p.coeff (j + 1) = 0)).resolve_left hne
    have hpC : p = C (p.coeff 0) := Polynomial.ext fun k => by
      cases k with
      | zero => simp
      | succ j => simp [hk j]
    exact Submodule.mem_span_singleton.2 ⟨p.coeff 0, by rw [smul_eq_C_mul, mul_one]; exact hpC.symm⟩

/-- `X ∈ A₊`: the coordinate vanishes at the point `0`. -/
theorem X_mem_positivePart : (X : ℂ[X]) ∈ polyAutO.positivePart :=
  Ideal.subset_span ⟨1, one_pos, by
    show (X : ℂ[X]) ∈ Module.End.eigenspace
      ((X : ℂ[X]) • derivative' : Derivation ℂ ℂ[X] ℂ[X]).toLinearMap ((1 : ℤ) : ℂ)
    rw [← monomial_one_one_eq_X]; exact_mod_cast monomial_mem_eigenspace 1 1⟩

/-- `1 ∉ A₊`: `A₊` is a proper ideal (the constants have eigenvalue `0`, not positive). -/
theorem one_not_mem_positivePart : (1 : ℂ[X]) ∉ polyAutO.positivePart := by
  have hle : polyAutO.positivePart ≤ RingHom.ker (constantCoeff (R := ℂ)) := by
    refine Ideal.span_le.2 fun a ⟨n, hn, ha⟩ => RingHom.mem_ker.2 ?_
    have h := coeff_of_mem_eigenspace ha 0
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa [hn0] using h.symm
  intro h1
  simpa using RingHom.mem_ker.1 (hle h1)

/-- Condition (71) fails for `ℂ[X]` with `X` of degree `1`: `L₁X = 1 ∉ A₊` (the source requires
the eigenvalues on `A/ℂ` to exceed `1` for (71) to be automatic). -/
theorem not_isLOneInvariant_polyAutO : ¬ polyAutO.IsLOneInvariant := fun h => by
  have := h X X_mem_positivePart
  exact one_not_mem_positivePart (by simpa [polyAutO] using this)

namespace AutOAlgebra

variable {A : Type*} [CommRing A] [Algebra ℂ A] {S : AutOAlgebra A}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- `(2L₀, L₋₁, -L₁)` is an `𝔰𝔩₂`-triple of derivations of `A` (when `L₀ ≠ 0`). -/
theorem isSl2Triple_derivations (h : S.lZero ≠ 0) :
    IsSl2Triple ((2 : ℂ) • S.lZero) S.lMinusOne (-S.lOne) :=
  { h_ne_zero := smul_ne_zero two_ne_zero h
    lie_e_f := by rw [lie_neg, lie_skew, S.lie_lOne_lMinusOne]
    lie_h_e_nsmul := by rw [smul_lie, S.lie_lZero_lMinusOne, two_smul, two_nsmul]
    lie_h_f_nsmul := by
      rw [smul_lie, lie_neg, S.lie_lZero_lOne, neg_neg, smul_neg, neg_neg, two_smul, two_nsmul] }

/-- `L₋₁` raises the `L₀`-eigenvalue by one (from `[L₀, L₋₁] = L₋₁`). -/
lemma lMinusOne_mem_eigenspace {a : A} {c : ℂ}
    (ha : a ∈ Module.End.eigenspace S.lZero.toLinearMap c) :
    S.lMinusOne a ∈ Module.End.eigenspace S.lZero.toLinearMap (c + 1) := by
  rw [Module.End.mem_eigenspace_iff] at ha ⊢
  have ha' : S.lZero a = c • a := ha
  have hb := congrArg (fun D : Derivation ℂ A A => D a) S.lie_lZero_lMinusOne
  simp only [Derivation.commutator_apply] at hb
  rw [sub_eq_iff_eq_add, ha', Derivation.map_smul] at hb
  change S.lZero (S.lMinusOne a) = (c + 1) • S.lMinusOne a
  rw [hb, add_smul, one_smul, add_comm]

/-- Under (71) each of `L₋₁, L₀, L₁` maps `A` into `A₊` (the `𝔰𝔩₂` fixes the point `0`). -/
lemma map_mem_positivePart (h71 : S.IsLOneInvariant) {D : Derivation ℂ A A}
    (hD : D = S.lMinusOne ∨ D = S.lZero ∨ D = S.lOne) (a : A) : D a ∈ S.positivePart := by
  have ha : a ∈ ⨆ n : ℤ, Module.End.eigenspace S.lZero.toLinearMap (n : ℂ) :=
    S.iSup_eigenspace ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => D x ∈ S.positivePart) ha
    (fun n x hx => ?_) (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  by_cases hn : 0 < n
  · have hxA : x ∈ S.positivePart := Ideal.subset_span ⟨n, hn, hx⟩
    rcases hD with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨n + 1, by omega, by
        push_cast; exact lMinusOne_mem_eigenspace hx⟩
    · have hx' : S.lZero x = (n : ℂ) • x := Module.End.mem_eigenspace_iff.1 hx
      rw [hx']
      exact Submodule.smul_of_tower_mem _ _ hxA
    · exact h71 x hxA
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (S.eigenspace_le_span_one n (by omega) hx)
    rw [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
    exact zero_mem _

/-- `L₋₁ A ⊂ A₊`, in particular `L₋₁ A₊ ⊂ A₊`, with no condition (71): `L₋₁` raises the
`L₀`-eigenvalue by one and kills the constants. -/
theorem lMinusOne_mem_positivePart (a : A) : S.lMinusOne a ∈ S.positivePart := by
  have ha : a ∈ ⨆ n : ℤ, Module.End.eigenspace S.lZero.toLinearMap (n : ℂ) :=
    S.iSup_eigenspace ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun x => S.lMinusOne x ∈ S.positivePart) ha
    (fun n x hx => ?_) (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  by_cases hn : 0 < n
  · exact Ideal.subset_span ⟨n + 1, by omega, by push_cast; exact lMinusOne_mem_eigenspace hx⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (S.eigenspace_le_span_one n (by omega) hx)
    rw [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
    exact zero_mem _

/-- `L₁` lowers the `L₀`-eigenvalue by one (from `[L₀, L₁] = -L₁`). -/
lemma lOne_mem_eigenspace {a : A} {c : ℂ}
    (ha : a ∈ Module.End.eigenspace S.lZero.toLinearMap c) :
    S.lOne a ∈ Module.End.eigenspace S.lZero.toLinearMap (c - 1) := by
  rw [Module.End.mem_eigenspace_iff] at ha ⊢
  have ha' : S.lZero a = c • a := ha
  have hb := congrArg (fun D : Derivation ℂ A A => D a) S.lie_lZero_lOne
  simp only [Derivation.commutator_apply, Derivation.neg_apply] at hb
  rw [sub_eq_iff_eq_add, ha', Derivation.map_smul] at hb
  change S.lZero (S.lOne a) = (c - 1) • S.lOne a
  rw [hb, sub_smul, one_smul, neg_add_eq_sub]

/-- Condition (71) holds when the eigenvalues of `L₀` on `A/ℂ` exceed `1` (eigenvalue `n ≤ 1`
only on constants): `L₁` maps an eigenvector of eigenvalue `n ≥ 2` to one of eigenvalue
`n - 1 ≥ 1`, and `A₊` is an ideal, `L₁` a derivation. -/
theorem isLOneInvariant_of_eigenspace_le (h : ∀ n : ℤ, n ≤ 1 →
    Module.End.eigenspace S.lZero.toLinearMap (n : ℂ) ≤ Submodule.span ℂ {1}) :
    S.IsLOneInvariant := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, hx⟩ := hx
    by_cases h1 : n ≤ 1
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h n h1 hx)
      rw [Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
      exact zero_mem _
    · exact Ideal.subset_span ⟨n - 1, by omega, by push_cast; exact lOne_mem_eigenspace hx⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx hLx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hLx) (Ideal.mul_mem_right _ _ hx)

/-- Evaluation at `0`, `A ⊗ 𝔤 → ℂ ⊗ 𝔤 ≅ 𝔤`. -/
abbrev evalZero (ev : A →ₐ[ℂ] ℂ) : A ⊗[ℂ] 𝔤 →ₗ[ℂ] 𝔤 :=
  TensorProduct.lid ℂ 𝔤 ∘ₗ ev.toLinearMap.rTensor 𝔤

lemma evalZero_tmul (ev : A →ₐ[ℂ] ℂ) (a : A) (x : 𝔤) : evalZero ev (a ⊗ₜ x) = ev a • x := by
  simp [evalZero]

/-- Evaluation at `0` is a Lie algebra map `A ⊗ 𝔤 → 𝔤`. -/
lemma evalZero_lie (ev : A →ₐ[ℂ] ℂ) (ξ η : A ⊗[ℂ] 𝔤) :
    evalZero ev ⁅ξ, η⁆ = ⁅evalZero (𝔤 := 𝔤) ev ξ, evalZero ev η⁆ := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | add ξ ξ' h h' => rw [add_lie, map_add, h, h', map_add, add_lie]
  | tmul a x =>
    induction η using TensorProduct.induction_on with
    | zero => simp
    | add η η' h h' => rw [lie_add, map_add, h, h', map_add, lie_add]
    | tmul b y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, evalZero_tmul, evalZero_tmul, evalZero_tmul,
        map_mul, smul_lie, lie_smul, mul_smul]

/-- Under (71), `ev ∘ Lᵢ = 0` on `A ⊗ 𝔤`. -/
lemma evalZero_rTensor (ev : A →ₐ[ℂ] ℂ) (hev : RingHom.ker ev = S.positivePart)
    (h71 : S.IsLOneInvariant) {D : Derivation ℂ A A}
    (hD : D = S.lMinusOne ∨ D = S.lZero ∨ D = S.lOne) (ξ : A ⊗[ℂ] 𝔤) :
    evalZero ev (D.toLinearMap.rTensor 𝔤 ξ) = 0 := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp
  | add ξ ξ' h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul a x =>
    have : ev (D a) = 0 := by
      rw [← RingHom.mem_ker, hev]; exact map_mem_positivePart h71 hD a
    rw [LinearMap.rTensor_tmul, evalZero_tmul]
    simp [this]

/-- `σ` is a Lie map `𝔰𝔩₂ → 𝔤`: `[σL₀, σL₋₁] = σL₋₁`, `[σL₀, σL₁] = -σL₁`, `[σL₁, σL₋₁] = 2σL₀`
(this is where condition (71) and `ker ev = A₊` enter). -/
theorem EquivariantBundle.sigma_lie (E : S.EquivariantBundle 𝔤) (ev : A →ₐ[ℂ] ℂ)
    (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant) :
    ⁅(E.sigma ev hev h71).2.1, (E.sigma ev hev h71).1⁆ = (E.sigma ev hev h71).1 ∧
      ⁅(E.sigma ev hev h71).2.1, (E.sigma ev hev h71).2.2⁆ = -(E.sigma ev hev h71).2.2 ∧
      ⁅(E.sigma ev hev h71).2.2, (E.sigma ev hev h71).1⁆ = (2 : ℂ) • (E.sigma ev hev h71).2.1 := by
  have h1 := congrArg (evalZero (𝔤 := 𝔤) ev) E.zero_minusOne
  have h2 := congrArg (evalZero (𝔤 := 𝔤) ev) E.zero_one
  have h3 := congrArg (evalZero (𝔤 := 𝔤) ev) E.one_minusOne
  simp only [map_add, map_sub, map_neg, map_smul, evalZero_lie,
    evalZero_rTensor ev hev h71 (Or.inl rfl), evalZero_rTensor ev hev h71 (Or.inr (Or.inl rfl)),
    evalZero_rTensor ev hev h71 (Or.inr (Or.inr rfl)), sub_zero, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The representative `(2σ(L₀), σ(L₋₁), -σ(L₁))` of `σ` is an `𝔰𝔩₂`-triple `(h, e, f)`. -/
theorem EquivariantBundle.sl2Class_isSl2Triple (E : S.EquivariantBundle 𝔤) (ev : A →ₐ[ℂ] ℂ)
    (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant)
    (h : (E.sigma ev hev h71).2.1 ≠ 0) :
    IsSl2Triple ((2 : ℂ) • (E.sigma ev hev h71).2.1) (E.sigma ev hev h71).1
      (-(E.sigma ev hev h71).2.2) := by
  obtain ⟨h1, h2, h3⟩ := E.sigma_lie ev hev h71
  exact { h_ne_zero := smul_ne_zero two_ne_zero h
          lie_e_f := by rw [lie_neg, lie_skew, h3]
          lie_h_e_nsmul := by rw [smul_lie, h1, two_smul, two_nsmul]
          lie_h_f_nsmul := by
            rw [smul_lie, lie_neg, h2, neg_neg, smul_neg, neg_neg, two_smul, two_nsmul] }

/-- The constant bundle `ξᵢ = 1 ⊗ eᵢ` of a triple with the `𝔰𝔩₂` relations. -/
def EquivariantBundle.const (eM eZ eP : 𝔤) (h₁ : ⁅eZ, eM⁆ = eM) (h₂ : ⁅eZ, eP⁆ = -eP)
    (h₃ : ⁅eP, eM⁆ = (2 : ℂ) • eZ) : S.EquivariantBundle 𝔤 where
  xiMinusOne := 1 ⊗ₜ eM
  xiZero := 1 ⊗ₜ eZ
  xiOne := 1 ⊗ₜ eP
  zero_minusOne := by
    simp [LinearMap.rTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul, h₁]
  zero_one := by
    simp [LinearMap.rTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul, h₂, TensorProduct.tmul_neg]
  one_minusOne := by
    simp [LinearMap.rTensor_tmul, LieAlgebra.ExtendScalars.bracket_tmul, h₃,
      TensorProduct.tmul_smul]

/-- `σ` of a constant bundle is its triple: evaluation at `0` of `1 ⊗ eᵢ` is `eᵢ`. -/
theorem EquivariantBundle.sigma_const (eM eZ eP : 𝔤) (h₁ : ⁅eZ, eM⁆ = eM)
    (h₂ : ⁅eZ, eP⁆ = -eP) (h₃ : ⁅eP, eM⁆ = (2 : ℂ) • eZ) (ev : A →ₐ[ℂ] ℂ)
    (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant) :
    (EquivariantBundle.const (S := S) eM eZ eP h₁ h₂ h₃).sigma ev hev h71 = (eM, eZ, eP) := by
  simp [EquivariantBundle.sigma, EquivariantBundle.const]

/-- The trivial bundle with the trivial action (`ξ = 0`, helper). -/
def EquivariantBundle.zero : S.EquivariantBundle 𝔤 :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

variable {G : Type*} [Group G] (Ad : Representation ℂ G 𝔤)
  (hAd : ∀ (x : G) (a b : 𝔤), Ad x ⁅a, b⁆ = ⁅Ad x a, Ad x b⁆)

lemma ad_inv_apply (x : G) (a : 𝔤) : Ad x⁻¹ (Ad x a) = a := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

include hAd in
lemma isSl2Triple_ad (x : G) {h e f : 𝔤} (t : IsSl2Triple h e f) :
    IsSl2Triple (Ad x h) (Ad x e) (Ad x f) :=
  { h_ne_zero := fun h0 => t.h_ne_zero (by simpa [ad_inv_apply] using congrArg (Ad x⁻¹) h0)
    lie_e_f := by rw [← hAd, t.lie_e_f]
    lie_h_e_nsmul := by rw [← hAd, t.lie_h_e_nsmul, map_nsmul]
    lie_h_f_nsmul := by rw [← hAd, t.lie_h_f_nsmul, map_neg, map_nsmul] }

include hAd in
/-- Conjugation by `Ad(G)` (Lie automorphisms) preserves `𝔰𝔩₂`-triples: every representative of
the class `sl2Class` of a bundle with `σ(L₀) ≠ 0` is an `𝔰𝔩₂`-triple. -/
theorem EquivariantBundle.isSl2Triple_of_sl2Class (E : S.EquivariantBundle 𝔤)
    (ev : A →ₐ[ℂ] ℂ) (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant)
    (h : (E.sigma ev hev h71).2.1 ≠ 0) (t : 𝔤 × 𝔤 × 𝔤)
    (ht : Quot.mk _ t = E.sl2Class Ad hAd ev hev h71) : IsSl2Triple t.1 t.2.1 t.2.2 := by
  have key : ∀ a b : 𝔤 × 𝔤 × 𝔤, Relation.EqvGen
      (fun t t' : 𝔤 × 𝔤 × 𝔤 => ∃ x : G, t' = (Ad x t.1, Ad x t.2.1, Ad x t.2.2)) a b →
      (IsSl2Triple a.1 a.2.1 a.2.2 ↔ IsSl2Triple b.1 b.2.1 b.2.2) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨x, rfl⟩ := hr
      refine ⟨isSl2Triple_ad Ad hAd x, fun hb => ?_⟩
      simpa [ad_inv_apply] using isSl2Triple_ad Ad hAd x⁻¹ hb
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ (Quot.eqvGen_exact ht)).2 (E.sl2Class_isSl2Triple ev hev h71 h)

/-- A nontrivial action at `0` is not conjugate to the trivial one: `σ ≠ 0` up to `Ad(G)`. -/
theorem EquivariantBundle.sl2Class_ne_zero (E : S.EquivariantBundle 𝔤) (ev : A →ₐ[ℂ] ℂ)
    (hev : RingHom.ker ev = S.positivePart) (h71 : S.IsLOneInvariant)
    (h : (E.sigma ev hev h71).2.1 ≠ 0) :
    E.sl2Class Ad hAd ev hev h71 ≠ EquivariantBundle.zero.sl2Class Ad hAd ev hev h71 :=
  fun heq => by
  have key := congrArg (Quot.lift (fun t : 𝔤 × 𝔤 × 𝔤 => t.1 = 0) fun a b ⟨x, hx⟩ => by
    subst hx
    refine propext ⟨fun ha => by simp [ha], fun ha => ?_⟩
    dsimp only at ha
    have hinv := ad_inv_apply Ad x a.1
    rw [ha, map_zero] at hinv
    exact hinv.symm) heq
  simp [EquivariantBundle.sl2Class, EquivariantBundle.sigma, EquivariantBundle.zero] at key
  exact h (by simp [EquivariantBundle.sigma, key])

end AutOAlgebra

/-- `A = ℂ` with the zero action: `A₊ = 0`, the point `0` is `id : ℂ → ℂ`. -/
def trivAutO : AutOAlgebra ℂ where
  lMinusOne := 0
  lZero := 0
  lOne := 0
  lie_lZero_lMinusOne := by simp
  lie_lZero_lOne := by simp
  lie_lOne_lMinusOne := by simp
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 (by simp)
  eigenspace_le_span_one _ _ x _ := Submodule.mem_span_singleton.2 ⟨x, by simp⟩

lemma positivePart_trivAutO : trivAutO.positivePart = ⊥ := by
  refine (Ideal.span_eq_bot).2 fun a ⟨n, hn, ha⟩ => ?_
  rw [Module.End.mem_eigenspace_iff] at ha
  have ha' : (n : ℂ) * a = 0 := by simpa [trivAutO, eq_comm] using ha
  exact (mul_eq_zero.mp ha').resolve_left (by exact_mod_cast hn.ne')

lemma ker_id_trivAutO : RingHom.ker (AlgHom.id ℂ ℂ) = trivAutO.positivePart := by
  rw [positivePart_trivAutO]; exact (RingHom.ker_eq_bot_iff_eq_zero _).2 fun x hx => hx

lemma isLOneInvariant_trivAutO : trivAutO.IsLOneInvariant := fun a _ => by
  simp [trivAutO]

section QuadModel

/-- The `L₀`-weight `∑ₖ sₖ (k + 2)` of the monomial `∏ₖ qₖ^{sₖ}`. -/
abbrev quadWeight (s : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun k : ℕ => k + 2) s

/-- A non-constant monomial has weight at least `2`. -/
lemma two_le_quadWeight {s : ℕ →₀ ℕ} (hs : s ≠ 0) : 2 ≤ quadWeight s := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hs
  rw [quadWeight, Finsupp.weight_apply, Finsupp.sum]
  calc 2 ≤ s i • (i + 2) := by
        rw [smul_eq_mul]
        have := Nat.one_le_iff_ne_zero.2 hi
        nlinarith
    _ ≤ ∑ j ∈ s.support, s j • (j + 2) :=
      Finset.single_le_sum (f := fun j => s j • (j + 2)) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)

/-- `L₋₁ qₖ = qₖ₊₁`. -/
def quadLMinusOne : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => MvPolynomial.X (k + 1)

/-- `L₀ qₖ = (k + 2) qₖ`. -/
def quadLZero : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => ((k : ℂ) + 2) • MvPolynomial.X k

/-- `L₁ qₖ = k (k + 3) qₖ₋₁`. -/
def quadLOne : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => ((k : ℂ) * (k + 3)) • MvPolynomial.X (k - 1)

/-- `L₀` multiplies the monomial `∏ₖ qₖ^{sₖ}` by its weight `∑ₖ sₖ (k + 2)`. -/
lemma quadLZero_monomial (s : ℕ →₀ ℕ) (a : ℂ) :
    quadLZero (MvPolynomial.monomial s a) =
      ((quadWeight s : ℕ) : ℂ) • MvPolynomial.monomial s a := by
  rw [quadLZero, MvPolynomial.mkDerivation_monomial, Finsupp.sum, quadWeight,
    Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : Finsupp.single i 1 ≤ s :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, MvPolynomial.monomial_mul,
    tsub_add_cancel_of_le h1, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [smul_eq_mul, Nat.cast_mul]
  push_cast
  ring

/-- `L₀` acts on the coefficient of `∏ₖ qₖ^{sₖ}` by the weight `∑ₖ sₖ (k + 2)`. -/
lemma coeff_quadLZero (p : MvPolynomial ℕ ℂ) (s : ℕ →₀ ℕ) :
    MvPolynomial.coeff s (quadLZero p) = (quadWeight s : ℂ) * MvPolynomial.coeff s p := by
  induction p using MvPolynomial.induction_on' with
  | monomial t a =>
    simp only [quadLZero_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

/-- An `L₀`-eigenvector of eigenvalue `c` has no monomials of weight `≠ c`. -/
lemma coeff_of_mem_eigenspace_quad {p : MvPolynomial ℕ ℂ} {c : ℂ}
    (hp : p ∈ Module.End.eigenspace quadLZero.toLinearMap c) (s : ℕ →₀ ℕ) :
    ((quadWeight s : ℂ) - c) * MvPolynomial.coeff s p = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hp
  have h := congrArg (MvPolynomial.coeff s) hp
  change MvPolynomial.coeff s (quadLZero p) = MvPolynomial.coeff s (c • p) at h
  rw [coeff_quadLZero, MvPolynomial.coeff_smul, smul_eq_mul] at h
  linear_combination h

/-- Every weight on `A/ℂ` is at least `2`: the eigenvalue-`n` eigenvectors, `n ≤ 1`, are
constants. -/
lemma eigenspace_quad_le_span_one (n : ℤ) (hn : n ≤ 1) :
    Module.End.eigenspace quadLZero.toLinearMap (n : ℂ) ≤ Submodule.span ℂ {1} := by
  intro p hp
  have hs : ∀ s, s ≠ 0 → MvPolynomial.coeff s p = 0 := fun s hs => by
    have hne : ((quadWeight s : ℕ) : ℂ) - (n : ℂ) ≠ 0 := fun h0 => by
      have h2 := two_le_quadWeight hs
      have h3 : ((quadWeight s : ℤ) : ℂ) = (n : ℂ) := by push_cast; linear_combination h0
      have h4 : (quadWeight s : ℤ) = n := by exact_mod_cast h3
      omega
    exact (mul_eq_zero.1 (coeff_of_mem_eigenspace_quad hp s)).resolve_left hne
  have hpC : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    ext s
    by_cases h : s = 0
    · subst h; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm h), hs s h]
  exact Submodule.mem_span_singleton.2 ⟨MvPolynomial.coeff 0 p, by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]; exact hpC.symm⟩

/-- A monomial is an `L₀`-eigenvector, of eigenvalue its weight. -/
lemma monomial_mem_eigenspace_quad (s : ℕ →₀ ℕ) (a : ℂ) :
    MvPolynomial.monomial s a ∈
      Module.End.eigenspace quadLZero.toLinearMap (((quadWeight s : ℕ) : ℤ) : ℂ) := by
  rw [Module.End.mem_eigenspace_iff]
  push_cast
  exact quadLZero_monomial s a

/-- The `𝔰𝔩₂` part of the functions on quadratic differentials, `A = ℂ[q₀, q₁, …]`
(`MvPolynomial ℕ ℂ`), `qₖ` up to rescaling the coefficient of `t^k dt²`: `qₖ` has `L₀`-weight
`k + 2`, `L₋₁ qₖ = qₖ₊₁`, `L₁ qₖ = k(k + 3) qₖ₋₁`, extended as derivations
(`MvPolynomial.mkDerivation`). The weights on `A/ℂ` are `≥ 2`, so (71) holds
(`isLOneInvariant_quadAutO`); the point `0` is `q = 0` (`ker_quadEv`). -/
def quadAutO : AutOAlgebra (MvPolynomial ℕ ℂ) where
  lMinusOne := quadLMinusOne
  lZero := quadLZero
  lOne := quadLOne
  lie_lZero_lMinusOne := MvPolynomial.derivation_ext fun k => by
    simp only [Derivation.commutator_apply, quadLZero, quadLMinusOne,
      MvPolynomial.mkDerivation_X, Derivation.map_smul]
    push_cast
    module
  lie_lZero_lOne := MvPolynomial.derivation_ext fun k => by
    simp only [Derivation.commutator_apply, quadLZero, quadLOne, MvPolynomial.mkDerivation_X,
      Derivation.map_smul, Derivation.neg_apply]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      module
  lie_lOne_lMinusOne := MvPolynomial.derivation_ext fun k => by
    simp only [Derivation.commutator_apply, quadLOne, quadLMinusOne, quadLZero,
      MvPolynomial.mkDerivation_X, Derivation.map_smul, Derivation.smul_apply, Nat.add_sub_cancel]
    rcases k with _ | k
    · simp only [CharP.cast_eq_zero, zero_mul, zero_smul, sub_zero]
      push_cast
      module
    · simp only [Nat.add_sub_cancel]
      push_cast
      module
  iSup_eigenspace := eq_top_iff.2 fun p _ => by
    induction p using MvPolynomial.induction_on' with
    | monomial s a => exact Submodule.mem_iSup_of_mem _ (monomial_mem_eigenspace_quad s a)
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  eigenspace_le_span_one n hn := eigenspace_quad_le_span_one n (by omega)

/-- Condition (71) holds for `quadAutO`: every eigenvalue of `L₀` on `A/ℂ` is `≥ 2`. -/
theorem isLOneInvariant_quadAutO : quadAutO.IsLOneInvariant :=
  AutOAlgebra.isLOneInvariant_of_eigenspace_le eigenspace_quad_le_span_one

/-- The point `0 ∈ Spec A`: `ev = constantCoeff`, all `qₖ ↦ 0`. -/
def quadEv : MvPolynomial ℕ ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval 0

/-- `ev` is the constant coefficient. -/
lemma quadEv_apply (p : MvPolynomial ℕ ℂ) : quadEv p = MvPolynomial.coeff 0 p := by
  simp [quadEv, MvPolynomial.constantCoeff_eq]

/-- `ker ev = A₊`: the constant coefficient vanishes exactly on the ideal spanned by the
eigenvectors of positive weight. -/
theorem ker_quadEv : RingHom.ker quadEv = quadAutO.positivePart := by
  ext p
  rw [RingHom.mem_ker, quadEv_apply]
  constructor
  · intro h0
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun s _ => ?_
    by_cases h : s = 0
    · subst h; rw [h0, MvPolynomial.monomial_zero]; exact zero_mem _
    · exact Ideal.subset_span ⟨_, by have := two_le_quadWeight h; omega,
        monomial_mem_eigenspace_quad s _⟩
  · intro hp
    have hle : quadAutO.positivePart ≤ RingHom.ker quadEv := by
      refine Ideal.span_le.2 fun a ⟨n, hn, ha⟩ => RingHom.mem_ker.2 ?_
      have h := coeff_of_mem_eigenspace_quad ha 0
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [quadEv_apply]
      simpa [hn0] using h
    simpa [quadEv_apply] using hle hp

/-- The action is non-degenerate: `L₀ q₀ = 2 q₀ ≠ 0`. -/
theorem quadLZero_ne_zero : quadAutO.lZero ≠ 0 := fun h => by
  have := congrArg (fun D : Derivation ℂ _ _ =>
    MvPolynomial.coeff (Finsupp.single 0 1) (D (MvPolynomial.X 0))) h
  simp [quadAutO, quadLZero, MvPolynomial.mkDerivation_X, MvPolynomial.coeff_X] at this

end QuadModel

section Principal

attribute [local instance] LieRing.ofAssociativeRing

open Matrix

local notation "gl₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- `[h/2, e] = e` in `𝔤𝔩₂`. -/
lemma gl2_lie_hHalf_e : ⁅(1 / 2 : ℂ) • (single 0 0 1 - single 1 1 1 : gl₂), (single 0 1 1 : gl₂)⁆ =
    single 0 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]; try norm_num)

/-- `[h/2, -f] = f` in `𝔤𝔩₂`. -/
lemma gl2_lie_hHalf_negF : ⁅(1 / 2 : ℂ) • (single 0 0 1 - single 1 1 1 : gl₂),
    -(single 1 0 1 : gl₂)⁆ = -(-single 1 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]; try norm_num)

/-- `[-f, e] = 2(h/2)` in `𝔤𝔩₂`. -/
lemma gl2_lie_negF_e : ⁅-(single 1 0 1 : gl₂), (single 0 1 1 : gl₂)⁆ =
    (2 : ℂ) • ((1 / 2 : ℂ) • (single 0 0 1 - single 1 1 1)) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [Ring.lie_def]; try norm_num)

/-- The principal `𝔰𝔩₂` bundle over the point `A = ℂ` with the zero action (helper: `trivAutO` is
degenerate, a point with all `Lᵢ = 0`): `L₋₁ ↦ e`, `L₀ ↦ h/2`, `L₁ ↦ -f`, where `σ` is defined. -/
def principalBundle : trivAutO.EquivariantBundle (Matrix (Fin 2) (Fin 2) ℂ) :=
  AutOAlgebra.EquivariantBundle.const _ _ _ gl2_lie_hHalf_e gl2_lie_hHalf_negF gl2_lie_negF_e

/-- The constant principal `GL₂`-bundle over `Spec ℂ[X]` (`polyAutO`, helper, not a model:
`polyAutO` fails (71), so `σ` is not defined on it): `ξ₋₁ = 1 ⊗ e`, `ξ₀ = 1 ⊗ h/2`,
`ξ₁ = 1 ⊗ (-f)`. The model is `quadBundle` below. -/
def polyBundle : polyAutO.EquivariantBundle (Matrix (Fin 2) (Fin 2) ℂ) :=
  AutOAlgebra.EquivariantBundle.const _ _ _ gl2_lie_hHalf_e gl2_lie_hHalf_negF gl2_lie_negF_e

/-- The bundle over `ℂ[X]` is not the trivial one: its gauge field `ξ₀` is non-zero (its value at
`X = 0` is `h/2`). -/
theorem polyBundle_xiZero_ne_zero : polyBundle.xiZero ≠ 0 := fun h => by
  have := congrArg ((TensorProduct.lid ℂ gl₂).toLinearMap ∘ₗ
    (Polynomial.aeval (0 : ℂ)).toLinearMap.rTensor gl₂) h
  simp [polyBundle, AutOAlgebra.EquivariantBundle.const] at this
  have := congrFun (congrFun this 0) 0
  simp at this

/-- The principal bundle acts non-trivially at `0`: `σ(L₀) = h/2 ≠ 0`. -/
theorem principalBundle_sigma_ne_zero :
    (principalBundle.sigma (AlgHom.id ℂ ℂ) ker_id_trivAutO isLOneInvariant_trivAutO).2.1 ≠ 0 := by
  rw [principalBundle, AutOAlgebra.EquivariantBundle.sigma_const]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- The `Aut O`-equivariant `GL₂`-bundle over `Spec A`, `A = quadAutO`, with constant gauge fields
the principal `𝔰𝔩₂`-triple: `ξ₋₁ = 1 ⊗ e`, `ξ₀ = 1 ⊗ h/2`, `ξ₁ = 1 ⊗ (-f)` (the relations hold
since `Lᵢ(1 ⊗ x) = 0`). -/
def quadBundle : quadAutO.EquivariantBundle (Matrix (Fin 2) (Fin 2) ℂ) :=
  AutOAlgebra.EquivariantBundle.const _ _ _ gl2_lie_hHalf_e gl2_lie_hHalf_negF gl2_lie_negF_e

/-- Over the model `quadAutO`, which satisfies (71), `σ` is defined at `ev = constantCoeff` and
acts non-trivially at `0`: `σ(L₀) = h/2 ≠ 0`. -/
theorem quadBundle_sigma_ne_zero :
    (quadBundle.sigma quadEv ker_quadEv isLOneInvariant_quadAutO).2.1 ≠ 0 := by
  rw [quadBundle, AutOAlgebra.EquivariantBundle.sigma_const]
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this

end Principal

