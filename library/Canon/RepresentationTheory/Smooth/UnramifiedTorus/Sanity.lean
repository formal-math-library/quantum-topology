import Canon.RepresentationTheory.Smooth.UnramifiedTorus
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.RingTheory.TensorProduct.Maps

universe u

open CategoryTheory TensorProduct
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample
open AlgebraicGeometry.AffineGroupScheme.TorusExample

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.UnramifiedTorusExample

/-- A point `(a, b)` of the `ax + b` group over `R`: `a ∈ Rˣ`, `b ∈ R`. -/
@[ext] structure AxB (R : Type u) [CommRing R] where
  /-- The linear part. -/
  a : Rˣ
  /-- The translation part. -/
  b : R

namespace AxB

variable {R : Type u} [CommRing R]

instance : Mul (AxB R) := ⟨fun x y => ⟨x.a * y.a, x.b + x.a * y.b⟩⟩
instance : One (AxB R) := ⟨⟨1, 0⟩⟩
instance : Inv (AxB R) := ⟨fun x => ⟨x.a⁻¹, -(↑x.a⁻¹ * x.b)⟩⟩

@[simp] theorem mul_a (x y : AxB R) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : AxB R) : (x * y).b = x.b + x.a * y.b := rfl
@[simp] theorem one_a : (1 : AxB R).a = 1 := rfl
@[simp] theorem one_b : (1 : AxB R).b = 0 := rfl
@[simp] theorem inv_a (x : AxB R) : x⁻¹.a = x.a⁻¹ := rfl
@[simp] theorem inv_b (x : AxB R) : x⁻¹.b = -(↑x.a⁻¹ * x.b) := rfl

instance : Group (AxB R) :=
  Group.ofLeftAxioms (fun x y z => AxB.ext (mul_assoc _ _ _) (by simp; ring))
    (fun x => AxB.ext (one_mul _) (by simp)) (fun x => AxB.ext (inv_mul_cancel _) (by simp))

/-- `AxB` on ring homomorphisms. -/
def map {S : Type u} [CommRing S] (φ : R →+* S) : AxB R →* AxB S where
  toFun x := ⟨Units.map φ x.a, φ x.b⟩
  map_one' := AxB.ext (map_one _) (map_zero _)
  map_mul' x y := AxB.ext (map_mul (Units.map (φ : R →* S)) _ _) (by
    simp only [mul_b, map_add, map_mul, Units.coe_map, MonoidHom.coe_coe])

/-- `t ↦ (t, 0)`. -/
def inl (R : Type u) [CommRing R] : Rˣ →* AxB R where
  toFun t := ⟨t, 0⟩
  map_one' := rfl
  map_mul' _ _ := AxB.ext rfl (by simp)

/-- `(a, b) ↦ a`. -/
def fst (R : Type u) [CommRing R] : AxB R →* Rˣ where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl

end AxB

variable (k : Type u) [CommRing k]

/-- The `ax + b` group `R ↦ Rˣ ⋉ R` over `k`. -/
def axb : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (AxB R)
  map f := GrpCat.ofHom (AxB.map (f.hom : _ →+* _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The `ax + b` group is corepresented by `k[ℤ] ⊗ k[x]`. -/
def axbCorep : (axb k ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ) ⊗[k] Polynomial k)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨(multiplicativeGroupCorepresentableBy k).homEquiv
          (CommAlgCat.ofHom (f.hom.comp Algebra.TensorProduct.includeLeft)),
        f.hom (1 ⊗ₜ Polynomial.X)⟩ : AxB Y)
      invFun := fun x => CommAlgCat.ofHom (Algebra.TensorProduct.productMap
        ((multiplicativeGroupCorepresentableBy k).homEquiv.symm (show AxB Y from x).a).hom
        (Polynomial.aeval (show AxB Y from x).b))
      left_inv := fun f => CommAlgCat.hom_ext (Algebra.TensorProduct.ext
        (by rw [CommAlgCat.hom_ofHom, Algebra.TensorProduct.productMap_left,
          Equiv.symm_apply_apply, CommAlgCat.hom_ofHom])
        (Polynomial.algHom_ext (by simp [← Algebra.TensorProduct.one_def])))
      right_inv := fun x => AxB.ext
        ((congrArg (multiplicativeGroupCorepresentableBy k).homEquiv (CommAlgCat.hom_ext
          (Algebra.TensorProduct.productMap_left _ _))).trans
          ((multiplicativeGroupCorepresentableBy k).homEquiv.apply_symm_apply _)) (by simp) }
  homEquiv_comp _ _ := AxB.ext (Units.ext rfl) rfl

instance : (axb k ⋙ forget GrpCat).IsCorepresentable := (axbCorep k).isCorepresentable

/-- `𝔾_m → ax + b`, `t ↦ (t, 0)`. -/
def gmToAxb : multiplicativeGroup k ⟶ axb k where
  app R := GrpCat.ofHom (AxB.inl R)
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => AxB.ext rfl (map_zero φ.hom).symm)

/-- `ax + b → 𝔾_m`, `(a, b) ↦ a`. -/
def axbToGm : axb k ⟶ multiplicativeGroup k where
  app R := GrpCat.ofHom (AxB.fst R)

/-- The torus `{(t, 0)} ≅ 𝔾_m` of the `ax + b` group. -/
def gmAxbSub : ClosedSubgroup (axb k) :=
  { group := multiplicativeGroup k, ι := gmToAxb k
    isClosedEmbedding := isClosedEmbedding_of_comp_eq_id (gmToAxb k) (axbToGm k) rfl }

/-- A closed subgroup is in its own conjugacy class (`g = 1`). -/
theorem mem_conjClass_self {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] (T : ClosedSubgroup G) : T ∈ T.conjClass :=
  ⟨1, fun R => by ext x; simp⟩

section Field

variable (K : Type u) [Field K]

local notation "K̄" => AlgebraicClosure K

/-- `A → 𝒪_K = A` is unramified. -/
theorem unramified_integralClosure_self (A : Type u) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra A K] [IsFractionRing A K] :
    Algebra.Unramified A (integralClosure A K) := by
  have : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  have : Algebra.Unramified A A := {}
  exact Algebra.Unramified.of_equiv ((Algebra.botEquivOfInjective
    (IsFractionRing.injective A K)).symm.trans (Subalgebra.equivOfEq _ _
      (IsIntegrallyClosedIn.integralClosure_eq_bot (R := A) (A := K)).symm))

variable (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K]
  [IsFractionRing A K]

/-- Example (Clay, Ex. 6.5.1): the split torus `𝔾_m ≤ 𝔾_m` over `K = Frac A` is unramified
(split over `L = K`). This rules out reading "unramified" as anisotropic over `L`, or demanding
an extension `L ≠ K`.
Catalogue: nt-def-unramified-torus. -/
theorem isUnramifiedTorus_self_multiplicativeGroup :
    (selfSub (multiplicativeGroup K)).IsUnramifiedTorus A :=
  ⟨isTorus_multiplicativeGroup K, K, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, unramified_integralClosure_self K A, 1, ⟨gmResSelfIso K⟩⟩

/-- Degenerate: the trivial subgroup (a rank-0 torus) of any `G` is an unramified torus. Catches a
definition excluding rank `0`.
Catalogue: nt-def-unramified-torus. -/
theorem isUnramifiedTorus_unitSub (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : (unitSub G).IsUnramifiedTorus A :=
  ⟨⟨0, isTorusOfRank_trivialGroup K⟩, K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, unramified_integralClosure_self K A, 0,
    ⟨isoSplitTorusZero _ fun _ => inferInstanceAs (Unique PUnit)⟩⟩

/-- Non-instance: `𝔾_a ≤ 𝔾_a` is not an unramified torus: over no `L` is `𝔾_a ≅ 𝔾_m^n`, since
`𝔾_m^n(L) → 𝔾_m^n(L[X])` is onto (units of `L[X]` are constants) while `X ∈ 𝔾_a(L[X])` is not
from `L`. Catches the torus conditions dropped (only the extension `L/K` constrained).
Catalogue: nt-def-unramified-torus. -/
theorem not_isUnramifiedTorus_additiveGroup :
    ¬ (selfSub (additiveGroup K)).IsUnramifiedTorus A := by
  rintro ⟨-, L, _, _, _, _, _, -, n, ⟨e⟩⟩
  let R₀ : CommAlgCat.{u} L := .of L L
  let R₁ : CommAlgCat.{u} L := .of L (Polynomial L)
  let φ : R₀ ⟶ R₁ := CommAlgCat.ofHom (Algebra.ofId L (Polynomial L))
  let x : (CommAlgCat.restrictScalarsAlgebraMap K L ⋙ additiveGroup K).obj R₁ :=
    Multiplicative.ofAdd Polynomial.X
  let y : Fin n → (Polynomial L)ˣ := (e.hom.app R₁).hom x
  have hc : ∀ i, ∃ c : Lˣ, Polynomial.C (c : L) = (y i : Polynomial L) := fun i => by
    obtain ⟨r, hr, h⟩ := Polynomial.isUnit_iff.mp (y i).isUnit
    exact ⟨hr.unit, h⟩
  choose c hc using hc
  let w := (e.app R₀).groupIsoToMulEquiv.symm (show (splitTorus L n).obj R₀ from c)
  have hw : (e.hom.app R₀).hom w = c := (e.app R₀).groupIsoToMulEquiv.apply_symm_apply _
  have h1 : ((splitTorus L n).map φ).hom c = y := funext fun i => Units.ext (by
    change algebraMap L (Polynomial L) (c i : L) = _
    rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    exact hc i)
  have hnat : (e.hom.app R₁).hom
      (((CommAlgCat.restrictScalarsAlgebraMap K L ⋙ additiveGroup K).map φ).hom w) =
      ((splitTorus L n).map φ).hom ((e.hom.app R₀).hom w) :=
    congrArg (fun f => f.hom w) (e.hom.naturality φ)
  have key : ((CommAlgCat.restrictScalarsAlgebraMap K L ⋙ additiveGroup K).map φ).hom w = x :=
    (e.app R₁).groupIsoToMulEquiv.injective (hnat.trans ((congrArg _ hw).trans h1))
  have h2 : algebraMap L (Polynomial L) (Multiplicative.toAdd w) = Polynomial.X :=
    congrArg Multiplicative.toAdd key
  rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply] at h2
  exact Polynomial.X_ne_C _ h2.symm

/-- Test (Clay Ex. 6.5.2, `GL₁`): `𝔾_m = GL₁` is `f`-minisotropic in itself: it is split but
central. Catches ⸢minisotropic⸣ read as anisotropic (split part trivial rather than central).
Catalogue: nt-def-f-minisotropic-torus. -/
theorem isMinisotropic_self_splitTorus_one : (selfSub (splitTorus K 1)).IsMinisotropic :=
  ⟨⟨1, isTorusOfRank_splitTorus K 1⟩, fun _ _ R _ g => @mul_comm (Fin 1 → (R : Type u)ˣ) _ _ g⟩

/-- Degenerate: the trivial torus is `f`-minisotropic in every `G`. Catches a definition demanding
a nontrivial torus or a nontrivial split part.
Catalogue: nt-def-f-minisotropic-torus. -/
theorem isMinisotropic_unitSub (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : (unitSub G).IsMinisotropic :=
  ⟨⟨0, isTorusOfRank_trivialGroup K⟩, fun _ _ _ _ g => (one_mul g).trans (mul_one g).symm⟩

end Field

/-- Non-instance over `f = 𝔽_2`: the split torus `{(t, 0)}` of the `ax + b` group is not
`f`-minisotropic: `(1 + ε, 0)` does not commute with `(1, 1)` over `𝔽_2[ε]`. Catches the centre
dropped, and the centre read on `f`-points only (`𝔾_m(𝔽_2) = 1` is central).
Catalogue: nt-def-f-minisotropic-torus. -/
theorem not_isMinisotropic_gmAxbSub : ¬ (gmAxbSub (ZMod 2)).IsMinisotropic := by
  rintro ⟨-, h⟩
  have := congrArg AxB.b (h (selfSub _) (isSplitTorus_multiplicativeGroup (ZMod 2))
    (.of (ZMod 2) (DualNumber (ZMod 2))) (epsUnit (ZMod 2)) (⟨1, 1⟩ : AxB (DualNumber (ZMod 2))))
  change (0 : DualNumber (ZMod 2)) + (epsUnit (ZMod 2) : DualNumber (ZMod 2)) * 1 =
    1 + ((1 : (DualNumber (ZMod 2))ˣ) : DualNumber (ZMod 2)) * 0 at this
  exact epsUnit_ne_one (ZMod 2) (Units.ext (by simpa using this))

/-- The root pairing of a rank-one torus on the apartment `ℝ`: no roots. -/
def rankOneTorus : RootPairing Empty ℝ (Module.Dual ℝ ℝ) ℝ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm _ := Equiv.refl _
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- With no roots, the whole apartment `ℝ` is a facet. -/
theorem isFacet_univ : BruhatTits.IsFacet (Set.range rankOneTorus.root') (Set.univ : Set ℝ) :=
  ⟨0, Set.ext fun _ => ⟨fun _ _ hψ => by obtain ⟨_, ⟨i, _⟩, _⟩ := hψ; exact i.elim,
    fun _ => trivial⟩⟩

/-- The constant family `G_F = 𝔾_m`. -/
abbrev gmFamily (K : Type u) [Field K] (_ : Set ℝ) : CommAlgCat.{u} K ⥤ GrpCat.{u} :=
  splitTorus K 1

/-- The identity identifications `G_{F₂} = G_{F₁}` for the trivial group `Nrm`. -/
def idIdentification (K : Type u) [Field K] :
    rankOneTorus.FacetGroupIdentification (gmFamily K) ⊥ Unit where
  toWeyl := 1
  toIso _ _ _ _ _ _ := Iso.refl _
  toIso_one _ _ _ := rfl
  toIso_inv _ _ _ _ _ _ _ := rfl
  toIso_mul _ _ _ _ _ _ _ _ _ _ _ := (Iso.refl_trans _).symm

/-- `ν(1) = id`: `A(F) = A(ν(1) F)`. -/
theorem affineSpan_idIdentification (K : Type u) [Field K] (F : Set ℝ) :
    affineSpan ℝ F = affineSpan ℝ ((((idIdentification K).toWeyl () :
      rankOneTorus.apartmentWeylGroup ⊥) : ℝ ≃ᵃ[ℝ] ℝ) '' F) := by
  simp [idIdentification]

section IndexSet

variable (K : Type u) [Field K]

local notation "K̄" => AlgebraicClosure K

/-- Test (Clay Ex. 6.5.2, `GL₁`): for `G_F = 𝔾_m` on the one facet `ℝ`, the class of `𝔾_m`
itself is in `I^m` (a maximal torus, minisotropic). Catches a maximality or minisotropy test that
excludes the split central torus.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem mem_minisotropicIndexSet_self :
    (⟨Set.univ, (selfSub (splitTorus K 1)).conjClass⟩ :
      Σ F : Set ℝ, Set (ClosedSubgroup (gmFamily K F))) ∈
      rankOneTorus.minisotropicIndexSet (gmFamily K) :=
  ⟨isFacet_univ, selfSub _, isMaximalTorus_self K, isMinisotropic_self_splitTorus_one K, rfl⟩

/-- Non-instance: the class of the trivial torus of `G_F = 𝔾_m` is not in `I^m` (it is
minisotropic but not maximal; a class equal to it consists of tori with trivial points, none
maximal). Catches the maximality dropped, which adds the trivial torus at every facet.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem not_mem_minisotropicIndexSet_unit :
    (⟨Set.univ, (unitSub (splitTorus K 1)).conjClass⟩ :
      Σ F : Set ℝ, Set (ClosedSubgroup (gmFamily K F))) ∉
      rankOneTorus.minisotropicIndexSet (gmFamily K) := by
  rintro ⟨-, T, hT, -, hC⟩
  have hC' : (unitSub (splitTorus K 1)).conjClass = T.conjClass := hC
  obtain ⟨g, hg⟩ : T ∈ (unitSub (splitTorus K 1)).conjClass := by
    rw [hC']; exact mem_conjClass_self T
  have hbot : ∀ R (x : (splitTorus K 1).obj R), x ∈ (T.ι.app R).hom.range → x = 1 := by
    intro R x hx
    rw [hg R] at hx
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨t, rfl⟩ := MonoidHom.mem_range.mp hz
    exact map_one _
  obtain ⟨y, hy⟩ := hT.2 (selfSub _) (isTorus_res_splitTorus_one K) (fun _ x _ => ⟨x, rfl⟩)
    (.of K̄ (DualNumber K̄)) ⟨fun _ => epsUnit K̄, rfl⟩
  have h1 : (fun _ => epsUnit K̄ : Fin 1 → (DualNumber K̄)ˣ) = 1 := hbot _ _ ⟨y, hy⟩
  exact epsUnit_ne_one K̄ (congrFun h1 0)

/-- Degenerate: a pair whose first entry is not a facet (`F = ∅`) is not in `I^m`. Catches the
facet condition dropped.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem empty_not_mem_minisotropicIndexSet (C : Set (ClosedSubgroup (splitTorus K 1))) :
    (⟨∅, C⟩ : Σ F : Set ℝ, Set (ClosedSubgroup (gmFamily K F))) ∉
      rankOneTorus.minisotropicIndexSet (gmFamily K) := by
  rintro ⟨⟨x, hx⟩, -⟩
  exact (Set.ext_iff.mp hx x).mpr (fun _ _ => rfl)

/-- Degenerate: `(F, ∅)` is not in `I^m`: a conjugacy class contains its torus. Catches a class
read as the conjugates by a possibly empty set, or as a non-reflexive relation.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem emptyClass_not_mem_minisotropicIndexSet :
    (⟨Set.univ, ∅⟩ : Σ F : Set ℝ, Set (ClosedSubgroup (gmFamily K F))) ∉
      rankOneTorus.minisotropicIndexSet (gmFamily K) := by
  rintro ⟨-, T, -, -, hC⟩
  have hC' : (∅ : Set (ClosedSubgroup (splitTorus K 1))) = T.conjClass := hC
  exact (hC' ▸ mem_conjClass_self T : T ∈ (∅ : Set (ClosedSubgroup (splitTorus K 1))))

/-- The relation `∼` is reflexive on the class of `𝔾_m` (identity identifications): a class is
saturated for ⸢same image⸣. Catches a relation comparing the classes as sets of closed-subgroup
data rather than by images, or only one inclusion.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem minisotropicIndexRel_self :
    (rankOneTorus).MinisotropicIndexRel (idIdentification K)
      ⟨Set.univ, (selfSub (splitTorus K 1)).conjClass⟩
      ⟨Set.univ, (selfSub (splitTorus K 1)).conjClass⟩ := by
  refine ⟨isFacet_univ, isFacet_univ, (), affineSpan_idIdentification K _, fun T₁ =>
    ⟨fun h => ⟨T₁, h, fun R => (Subgroup.map_id _).symm⟩, ?_⟩⟩
  rintro ⟨T₂, ⟨g, hg⟩, hR⟩
  exact ⟨g, fun R => ((hR R).trans (Subgroup.map_id _)).trans (hg R)⟩

/-- `(F, C) ∼ (F, ∅)` iff `C = ∅`. Catches a relation with one inclusion only.
Catalogue: nt-def-index-set-of-facet-minisotropic-torus-class-pairs. -/
theorem minisotropicIndexRel_empty_iff (C : Set (ClosedSubgroup (splitTorus K 1))) :
    (rankOneTorus).MinisotropicIndexRel (idIdentification K)
      (⟨Set.univ, C⟩ : Σ F : Set ℝ, Set (ClosedSubgroup (gmFamily K F))) ⟨Set.univ, ∅⟩ ↔
      C = ∅ := by
  constructor
  · rintro ⟨_, _, _, _, h⟩
    exact Set.eq_empty_of_forall_notMem fun T hT => by
      obtain ⟨_, hT₂, -⟩ := (h T).mp hT
      exact hT₂
  · rintro rfl
    exact ⟨isFacet_univ, isFacet_univ, (), affineSpan_idIdentification K _, fun _ =>
      ⟨fun h => h.elim, by rintro ⟨_, h, _⟩; exact h.elim⟩⟩

end IndexSet

end AlgebraicGeometry.AffineGroupScheme.UnramifiedTorusExample

namespace CoxeterSystem.AnisotropicExample

/-- A conjugate of a simple reflection is not `1`: `ℓ(s) = 1`. -/
theorem ne_one_of_isConj_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) {w : W} (hw : IsConj (cs.simple i) w) : w ≠ 1 := by
  rintro rfl
  have h := cs.length_simple i
  rw [isConj_one_left.mp hw, cs.length_one] at h
  exact zero_ne_one h

/-- Test (Clay Ex. 6.5.2, `SL₂`): in `W(A₁) = ⟨s⟩` the nontrivial class `{s}` is anisotropic
(the `f`-minisotropic maximal torus of `SL₂`). Catches the improper parabolic `W_S = W` counted.
Catalogue: nt-def-anisotropic-conjugacy-class-weyl-group. -/
theorem isAnisotropicClass_simple_A1 :
    (CoxeterMatrix.A 1).toCoxeterSystem.IsAnisotropicClass
      (ConjClasses.mk ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)) := by
  intro J hJ w hw hmem
  have hJ0 : J = ∅ := Set.eq_empty_of_forall_notMem fun i hi =>
    hJ (Set.eq_univ_of_forall fun j => by rwa [Subsingleton.elim j i])
  rw [hJ0, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
  exact ne_one_of_isConj_simple _ 0
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hw)).symm hmem

/-- Test (Clay Ex. 6.5.2, `SL₂`): in `W(A₁)` the trivial class (the split torus) is not
anisotropic: it meets `W_∅ = 1`. Catches `J = ∅` excluded from the proper parabolics.
Catalogue: nt-def-anisotropic-conjugacy-class-weyl-group. -/
theorem not_isAnisotropicClass_one_A1 :
    ¬ (CoxeterMatrix.A 1).toCoxeterSystem.IsAnisotropicClass (ConjClasses.mk 1) :=
  fun h => h ∅ Set.empty_ne_univ 1 ConjClasses.mem_carrier_mk (one_mem _)

/-- Degenerate (Clay Ex. 6.5.2, `GL₁`): with no simple reflections (`A₀`, a torus) every class is
anisotropic, there being no proper parabolic. Catches a definition demanding a nontrivial class.
Catalogue: nt-def-anisotropic-conjugacy-class-weyl-group. -/
theorem isAnisotropicClass_A0 (c : ConjClasses (CoxeterMatrix.A 0).Group) :
    (CoxeterMatrix.A 0).toCoxeterSystem.IsAnisotropicClass c :=
  fun _ hJ => absurd (Set.eq_univ_of_forall fun i => i.elim0) hJ

/-- Non-instance (`SL₃`): in `W(A₂)` the class of a simple reflection `s₀` is not anisotropic: it
meets the proper parabolic `W_{0} = ⟨s₀⟩`. Catches ⸢anisotropic⸣ read as ⸢nontrivial⸣ (only
`W_∅` tested).
Catalogue: nt-def-anisotropic-conjugacy-class-weyl-group. -/
theorem not_isAnisotropicClass_simple_A2 :
    ¬ (CoxeterMatrix.A 2).toCoxeterSystem.IsAnisotropicClass
      (ConjClasses.mk ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0)) :=
  fun h => h {0} (fun hJ => absurd ((Set.ext_iff.mp hJ 1).mpr trivial) (by simp)) _
    ConjClasses.mem_carrier_mk (Subgroup.subset_closure ⟨0, rfl, rfl⟩)

end CoxeterSystem.AnisotropicExample
