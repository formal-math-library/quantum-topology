/-
Tests of the pullback of cohomology classes of a categorical group to a group.
-/
import Canon.AlgebraicTopology.Cohomology.CentralExtension
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.FurtherTheory.CrossedTwist.Torsor
import Canon.Lemmas.FurtherTheory.FourthInvariant.CocycleFunctor
import Canon.Lemmas.FurtherTheory.FourthInvariant.KInvariant
import Canon.Lemmas.FurtherTheory.FourthInvariant.NonzeroClass
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Tests of the pullback of cohomology classes of a categorical group to a group

A monoidal functor is a map of the nerves as simplicial sets, and induces the map of that in
cohomology.  The induced maps are functorial, the same for isomorphic functors, isomorphisms for
equivalences and zero in positive degrees for constant maps.

The isomorphism of the cohomology of `BG` with that of `G` is natural in the group.  In degree zero
it gives the value at the vertex, in degree one the homomorphism of the values at the edges, and its
inverse takes an inhomogeneous cocycle to its values at the consecutive edges of the simplices.  So
the integral cohomology of `B(ℤ/n)` is zero in odd degrees and `ℤ/n` in positive even ones.

For the identity of a group the pullback is that isomorphism, and along a homomorphism `ρ` of groups
it is `ρ^*`.  So it gives back the obstruction to a lift to `K` of a homomorphism to the group
`π₁(K)` of isomorphism classes, when `K` acts trivially on the automorphisms of its unit: that is
the pullback of a class of `π₁(K)`.  For any action it is the same pullback, with coefficients in a
module over `π₁(K)`.

The cocycle of the pulled back class has the values of the given one at the simplices with vertices
`1, g₁, g₁ g₂, …`.  In degree one it is the homomorphism of the values at the images of the edges,
so that the tautological class of an abelian group comes back along a homomorphism as that
homomorphism.  In degree two the tautological class of `K(A, 2)` comes back along a functor as the
class of its tensorators, and every class of degree two arises so.  A class of the group of
isomorphism classes comes back along the homomorphism of groups.  In degree four a lift of a Klein
group of braided autoequivalences pulls some class back to a non-zero one, and the pulled back
k-invariant governs the extensions with a given lift.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.PullbackSanity

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology TensorCat
  Functor.LaxMonoidal

universe w v u t v' u' v'' u''

section InducedMap

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
  {K'' : Type u''} [Category.{v''} K''] [MonoidalCategory K''] [IsCategoricalGroup K'']
  {A : Type w} [AddCommGroup A] {n : ℕ}

/-- The identity functor, the identity map of `BK`, induces the identity. -/
theorem map_identity (κ : classifyingCohomology K A n) :
    classifyingCohomology.map { toFunctor := 𝟭 K } A n κ = κ :=
  classifyingCohomology.map_id A κ

/-- **Contravariance**: a composite of functors induces the composite of the maps in the other
order. -/
theorem map_composite (F : MonoidalFunctor K K') (F' : MonoidalFunctor K' K'')
    (κ : classifyingCohomology K'' A n) :
    classifyingCohomology.map { toFunctor := F.toFunctor ⋙ F'.toFunctor } A n κ =
      classifyingCohomology.map F A n (classifyingCohomology.map F' A n κ) :=
  classifyingCohomology.map_comp A F F' κ

/-- **A constant map** `BK → BK'` sends classes of positive degree to zero. -/
theorem map_trivial (κ : classifyingCohomology K' A (n + 1)) :
    classifyingCohomology.map (MonoidalFunctor.trivial K K') A (n + 1) κ = 0 := by
  let P : MonoidalFunctor K (Discrete PUnit.{w + 1}) := MonoidalFunctor.trivial _ _
  let T : MonoidalFunctor (Discrete PUnit.{w + 1}) K' := MonoidalFunctor.trivial _ _
  have h : MonoidalFunctor.trivial K K' = { toFunctor := P.toFunctor ⋙ T.toFunctor } := by
    refine congrArg (fun M => MonoidalFunctor.mk ((Functor.const K).obj (𝟙_ K')) M) ?_
    ext
    · exact (Category.comp_id _).symm
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
  have := ModuleCat.subsingleton_of_isZero
    (isZero_groupCohomology_succ_of_subsingleton (trivialModule.{w, 0} A PUnit.{w + 1}) n)
  have := (discreteCohomologyEquiv.{w, 0} A PUnit.{w + 1} (n + 1)).injective.subsingleton
  rw [h, classifyingCohomology.map_comp,
    Subsingleton.elim (classifyingCohomology.map T A (n + 1) κ) 0, map_zero]

end InducedMap

section Equivalence

variable {K K' : Type (max w t)} [Category.{max w t} K] [MonoidalCategory K] [IsCategoricalGroup K]
  [Category.{max w t} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
  {A : Type w} [AddCommGroup A]

/-- **Isomorphic functors**, which are homotopic maps `BK → BK'`, induce the same map. -/
theorem map_iso {F F' : MonoidalFunctor K K'} (e : F ≅ F') (n : ℕ) :
    classifyingCohomology.map F A n = classifyingCohomology.map F' A n :=
  AddMonoidHom.ext fun κ => (classifyingCohomology.map_eq_of_iso.{max w t, max w t, w, t} e κ).symm

/-- **An equivalence**, which is a homotopy equivalence of `BK` and `BK'`, induces an isomorphism.
-/
theorem bijective_map {F : MonoidalFunctor K K'} {F' : MonoidalFunctor K' K}
    (e : MonoidalFunctor.mk (F.toFunctor ⋙ F'.toFunctor) ≅ { toFunctor := 𝟭 K })
    (e' : MonoidalFunctor.mk (F'.toFunctor ⋙ F.toFunctor) ≅ { toFunctor := 𝟭 K' }) (n : ℕ) :
    Function.Bijective (classifyingCohomology.map F A n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨classifyingCohomology.map F' A n,
    fun κ => ?_, fun κ => ?_⟩
  · rw [← classifyingCohomology.map_comp, map_iso.{w, t} e', classifyingCohomology.map_id]
  · rw [← classifyingCohomology.map_comp, map_iso.{w, t} e, classifyingCohomology.map_id]

end Equivalence

section ClassifyingSpaces

variable {K K' : Type u} [Category.{u} K] [MonoidalCategory K] [IsCategoricalGroup K]
  [Category.{u} K'] [MonoidalCategory K'] [IsCategoricalGroup K'] {A G : Type u} [AddCommGroup A]
  [Group G]

/-- The map `BF : BK → BK'` of classifying spaces, as a map of simplicial sets. -/
def mapNerve (F : MonoidalFunctor K K') : classifyingSSet K ⟶ classifyingSSet K' where
  app _ := ↾fun x => Simplex.map F x

/-- **The induced map is that of `BF : BK → BK'`** in the cohomology of simplicial sets. -/
theorem map_eq_simplicialCohomology_map (F : MonoidalFunctor K K') {n : ℕ}
    (κ : classifyingCohomology K' A n) :
    classifyingCohomology.map F A n κ = SSet.simplicialCohomology.map (mapNerve F) n κ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  rfl

/-- **The pullback is that of the map `BL : BG → BK`** in the cohomology of simplicial sets,
followed by the isomorphism of the cohomology of `BG` with that of `G`. -/
theorem kInvariantPullback_eq_map (L : MonoidalFunctor (Discrete G) K) {n : ℕ}
    (κ : classifyingCohomology K A n) :
    kInvariantPullback.{u, u, u, 0} L κ =
      discreteCohomologyEquiv.{u, 0} A G n (SSet.simplicialCohomology.map (mapNerve L) n κ) :=
  congrArg (discreteCohomologyEquiv.{u, 0} A G n) (map_eq_simplicialCohomology_map L κ)

end ClassifyingSpaces

section GroupCohomology

variable {A : Type w} [AddCommGroup A] {G H : Type (max w t)} [Group G] [Group H] {n : ℕ}

/-- **Naturality**: the map that a homomorphism of groups induces in the cohomology of classifying
spaces is that of group cohomology. -/
theorem discreteCohomologyEquiv_map (f : G →* H) (κ : classifyingCohomology (Discrete H) A n) :
    discreteCohomologyEquiv.{w, t} A G n
        (classifyingCohomology.map { toFunctor := Discrete.monoidalFunctor f } A n κ) =
      map f (𝟙 (trivialModule.{w, t} A G)) n (discreteCohomologyEquiv.{w, t} A H n κ) :=
  barClass_map f κ

/-- **The inverse**: the class of an inhomogeneous cocycle of `G` comes from that of the cocycle of
`BG` whose value at a simplex is the one at the sequence of its consecutive edges. -/
theorem exists_discreteCohomologyEquiv_eq (z : cocycles (trivialModule.{w, t} A G) n) :
    ∃ c : (coboundary (Discrete G) A n).ker,
      discreteCohomologyEquiv.{w, t} A G n (classifyingCohomology.mk c) = π _ n z ∧
        ∀ x, ULift.up (c.1 x) = iCocycles _ n z fun i =>
          (Simplex.edge x i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).le).as := by
  obtain ⟨c, hc⟩ := (bijective_barCochain.{w, t} (A := A) (G := G) n).2 (iCocycles _ n z)
  have h : coboundary (Discrete G) A n c = 0 := by
    refine (bijective_barCochain.{w, t} (n + 1)).1 ?_
    rw [← d_barCochain, hc, TrivialCup.d_iCocycles]
    rfl
  refine ⟨⟨c, AddMonoidHom.mem_ker.2 h⟩, congrArg (π (trivialModule.{w, t} A G) n)
    ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance ((iCocycles_mk _ _).trans hc)),
    fun x => ?_⟩
  rw [← hc]
  exact congrArg (fun y => ULift.up (c y))
    (simplex_discrete_ext fun i j p => edge_eq_partialProd x p)

/-- **In degree zero** a class of `G` is the value of its cocycle at the vertex of `BG`. -/
theorem discreteCohomologyEquiv_zero (c : (coboundary (Discrete G) A 0).ker)
    (x : Simplex (Discrete G) (Fin 1)) :
    (H0IsoOfIsTrivial (trivialModule.{w, t} A G)).hom
        (discreteCohomologyEquiv.{w, t} A G 0 (classifyingCohomology.mk c)) =
      ULift.up (c.1 x) := by
  have hc : inhomogeneousCochains.d (trivialModule.{w, t} A G) 0 (barCochain.{w, t} c.1) = 0 := by
    rw [d_barCochain, AddMonoidHom.mem_ker.1 c.2]
    rfl
  refine (ConcreteCategory.congr_hom (π_comp_H0IsoOfIsTrivial_hom (trivialModule.{w, t} A G))
    (cocyclesMk _ hc)).trans ?_
  refine (congrArg (cochainsIso₀ (trivialModule.{w, t} A G)).hom (iCocycles_mk _ hc)).trans ?_
  exact congrArg (fun y => ULift.up (c.1 y))
    (simplex_discrete_ext fun i j p => ((edge_eq_partialProd x p).trans (congrArg
      (fun v : Fin 0 → G => (Fin.partialProd v i)⁻¹ * Fin.partialProd v j)
        (Subsingleton.elim _ _))).symm)

/-- So the cohomology of `BG` in degree zero is the group of coefficients. -/
theorem nonempty_zero_addEquiv : Nonempty (classifyingCohomology (Discrete G) A 0 ≃+ A) :=
  ⟨(discreteCohomologyEquiv.{w, t} A G 0).trans
    ((H0IsoOfIsTrivial (trivialModule.{w, t} A G)).toLinearEquiv.toAddEquiv.trans AddEquiv.ulift)⟩

end GroupCohomology

section Cyclic

open Rep.FiniteCyclicGroup

variable (n : ℕ) [NeZero n]

/-- The element `1` generates the cyclic group. -/
theorem mem_zpowers (x : Multiplicative (ZMod n)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) :=
  ⟨x.toAdd.val, by
    change Multiplicative.ofAdd _ = x
    simp⟩

/-- The norm of the coefficients `ℤ` is the multiplication by `n`. -/
theorem norm_trivialModule (x : trivialModule.{0, 0} ℤ (Multiplicative (ZMod n))) :
    (trivialModule.{0, 0} ℤ (Multiplicative (ZMod n))).norm.hom.toLinearMap x = n • x := by
  change (Representation.norm _) x = _
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
  change ∑ _h : Multiplicative (ZMod n), x = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]

/-- **The cohomology of `B(ℤ/n)`** with coefficients `ℤ` vanishes in odd degrees. -/
theorem subsingleton_cyclic {q : ℕ} (hq : Odd q) :
    Subsingleton (classifyingCohomology (Discrete (Multiplicative (ZMod n))) ℤ q) := by
  let M := trivialModule.{0, 0} ℤ (Multiplicative (ZMod n))
  let S := subCompNormHom M (Multiplicative.ofAdd (1 : ZMod n))
  let e := groupCohomologyIsoOdd M _ (mem_zpowers n) q hq
  have h (x : groupCohomology M q) : x = 0 := by
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance (e.hom x)
    obtain ⟨y, rfl⟩ : ∃ y, groupCohomologyπOdd M _ (mem_zpowers n) q hq y = x := by
      refine ⟨S.moduleCatCyclesIso.hom z, ?_⟩
      change e.inv (S.homologyπ (S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom z))) = x
      rw [S.moduleCatCyclesIso.hom_inv_id_apply, hz, e.hom_inv_id_apply]
    have hy : n • y.1 = 0 := (norm_trivialModule n y.1).symm.trans y.2
    have : y = 0 := Subtype.ext (ULift.ext _ _ (by
      have := congrArg ULift.down hy
      change n • y.1.down = 0 at this
      simpa [NeZero.ne n] using this))
    rw [this, map_zero]
  exact ⟨fun x y => (discreteCohomologyEquiv.{0, 0} ℤ _ q).injective ((h _).trans (h _).symm)⟩

/-- In positive even degrees it is `ℤ/n`. -/
theorem nonempty_cyclic_addEquiv {q : ℕ} [NeZero q] (hq : Even q) :
    Nonempty (classifyingCohomology (Discrete (Multiplicative (ZMod n))) ℤ q ≃+ ZMod n) := by
  let M := trivialModule.{0, 0} ℤ (Multiplicative (ZMod n))
  let g : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
  let S := normHomCompSub M g
  let e := groupCohomologyIsoEven M _ (mem_zpowers n) q hq
  have hg (x : M) : (Rep.applyAsHom M g - 𝟙 M).hom.toLinearMap x = 0 := sub_self x
  let f : ℤ →+ groupCohomology M q := AddMonoidHom.mk' (fun a =>
    groupCohomologyπEven M g (mem_zpowers n) q hq ⟨ULift.up a, hg _⟩) fun a b => by
      rw [← map_add]; rfl
  have hf : Function.Surjective f := fun x => by
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance (e.hom x)
    obtain ⟨y, rfl⟩ : ∃ y, groupCohomologyπEven M g (mem_zpowers n) q hq y = x := by
      refine ⟨S.moduleCatCyclesIso.hom z, ?_⟩
      change e.inv (S.homologyπ (S.moduleCatCyclesIso.inv (S.moduleCatCyclesIso.hom z))) = x
      rw [S.moduleCatCyclesIso.hom_inv_id_apply, hz, e.hom_inv_id_apply]
    exact ⟨y.1.down, rfl⟩
  have hk : f.ker = AddSubgroup.zmultiples (n : ℤ) := by
    ext a
    rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
    refine (groupCohomologyπEven_eq_zero_iff M g (mem_zpowers n) q hq _).trans
      ⟨fun ⟨x, hx⟩ => ⟨x.down, ?_⟩, fun ⟨b, hb⟩ => ⟨ULift.up b, ?_⟩⟩
    · exact (congrArg ULift.down (hx.symm.trans (norm_trivialModule n x))).trans (nsmul_eq_mul _ _)
    · exact (norm_trivialModule n _).trans (ULift.ext _ _ ((nsmul_eq_mul _ _).trans hb.symm))
  exact ⟨((discreteCohomologyEquiv.{0, 0} ℤ _ q).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hk))).trans (Int.quotientZMultiplesNatEquivZMod n)⟩

end Cyclic

variable {K : Type u} [Category.{max v u} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {A : Type w} [AddCommGroup A] {G H : Type (max w t)} [Group G] [Group H]
  (L : MonoidalFunctor (Discrete G) K)

/-- **Along the identity of a group** the pullback is the isomorphism of the cohomology of the
classifying space with group cohomology. -/
theorem kInvariantPullback_identity {n : ℕ} (κ : classifyingCohomology (Discrete G) A n) :
    kInvariantPullback.{w, 0, max w t, t} { toFunctor := 𝟭 (Discrete G) } κ =
      discreteCohomologyEquiv.{w, t} A G n κ :=
  congrArg (discreteCohomologyEquiv.{w, t} A G n) (classifyingCohomology.map_id A κ)

/-- **Functoriality in the group**: pulling back along `L` and then along a homomorphism of groups
is pulling back along their composite. -/
theorem kInvariantPullback_comp (f : H →* G) {n : ℕ} (κ : classifyingCohomology K A n) :
    kInvariantPullback.{w, v, u, t} { toFunctor := Discrete.monoidalFunctor f ⋙ L.toFunctor } κ =
      map f (𝟙 (trivialModule.{w, t} A H)) n (kInvariantPullback.{w, v, u, t} L κ) :=
  kInvariantPullback_comp_monoidalFunctor f L κ

/-- **Functoriality in the categorical group**: along a composite the class is pulled back along the
map of classifying spaces first. -/
theorem kInvariantPullback_postcomp {K' : Type u'} [Category.{max v' u'} K'] [MonoidalCategory K']
    [IsCategoricalGroup K'] (F : MonoidalFunctor K K') {n : ℕ} (κ : classifyingCohomology K' A n) :
    kInvariantPullback.{w, v', u', t} { toFunctor := L.toFunctor ⋙ F.toFunctor } κ =
      kInvariantPullback.{w, v, u, t} L (classifyingCohomology.map F A n κ) :=
  congrArg (barClass n) (classifyingCohomology.map_comp A L F κ)

/-- **Along a homomorphism `ρ` of groups**, a functor between their discrete categorical groups, the
pullback is `ρ^*` on group cohomology. -/
theorem kInvariantPullback_homomorphism (ρ : G →* H) {n : ℕ}
    (κ : classifyingCohomology (Discrete H) A n) :
    kInvariantPullback.{w, 0, max w t, t} { toFunctor := Discrete.monoidalFunctor ρ } κ =
      map ρ (𝟙 (trivialModule.{w, t} A G)) n (discreteCohomologyEquiv.{w, t} A H n κ) :=
  barClass_map ρ κ

/-- **Along the trivial functor**, a constant map `BG → BK`, classes of positive degree go to zero.
-/
theorem kInvariantPullback_trivial {n : ℕ} (κ : classifyingCohomology K A (n + 1)) :
    kInvariantPullback.{w, v, u, t} (MonoidalFunctor.trivial (Discrete G) K) κ = 0 :=
  (congrArg (discreteCohomologyEquiv.{w, t} A G (n + 1)) (map_trivial κ)).trans (map_zero _)

/-- Isomorphic functors, which are homotopic maps `BG → BK`, pull a class back to the same class. -/
theorem kInvariantPullback_iso {L L' : MonoidalFunctor (Discrete G) K} (e : L ≅ L') {n : ℕ}
    (κ : classifyingCohomology K A n) :
    kInvariantPullback.{w, v, u, t} L κ = kInvariantPullback.{w, v, u, t} L' κ :=
  (kInvariantPullback_eq_of_iso e κ).symm

/-- **The pulled back cocycle** of `G`: its value at `(g₁, …, gₙ)` is that of the cocycle of `BK` at
the simplex with vertices `1, g₁, g₁ g₂, …`, edges the values of `L` and triangles its tensorators.
-/
theorem exists_kInvariantPullback_eq {n : ℕ} (c : (coboundary K A n).ker) :
    ∃ z : cocycles (trivialModule.{w, t} A G) n,
      kInvariantPullback.{w, v, u, t} L (classifyingCohomology.mk c) = π _ n z ∧
        ∀ g, iCocycles _ n z g = ULift.up (c.1 (Simplex.ofVertices L (Fin.partialProd g))) := by
  have hc : inhomogeneousCochains.d (trivialModule.{w, t} A G) n
      (barCochain.{w, t} (cochainPullback L A n c.1)) = 0 := by
    rw [d_barCochain]
    exact congrArg (fun b => barCochain.{w, t} (cochainPullback L A (n + 1) b)) c.2
  refine ⟨cocyclesMk _ hc, rfl, fun g => ?_⟩
  rw [← Simplex.map_discreteSimplex]
  exact congrFun (iCocycles_mk _ hc) g

/-- In degree one the pulled back class is the homomorphism of the values at the images of the
edges. -/
theorem kInvariantPullback_one (c : (coboundary K A 1).ker) (g : G) :
    (H1IsoOfIsTrivial (trivialModule.{w, t} A G)).hom
        (kInvariantPullback.{w, v, u, t} L (classifyingCohomology.mk c)) (Additive.ofMul g) =
      ULift.up (c.1 (Simplex.ofVertices L ![1, g])) := by
  obtain ⟨z, h, hz⟩ := exists_kInvariantPullback_eq.{w, v, u, t} L c
  have e : π (trivialModule.{w, t} A G) 1 z = H1π _ ((isoCocycles₁ _).hom z) := by simp [H1π]
  rw [h, e, H1IsoOfIsTrivial_H1π_apply_apply]
  refine (congrFun (ConcreteCategory.congr_hom
    (isoCocycles₁_hom_comp_i (trivialModule.{w, t} A G)) z) g).trans ((hz fun _ => g).trans ?_)
  refine congrArg (fun P => ULift.up (c.1 (Simplex.ofVertices L P))) (funext fun i => ?_)
  fin_cases i
  · exact Fin.partialProd_zero _
  · exact (Fin.partialProd_succ _ 0).trans ((congrArg (· * g) (Fin.partialProd_zero _)).trans
      (one_mul g))

section Tautological

variable {A : Type w} [AddCommGroup A] {G : Type (max w t)} [Group G]

variable (A) in
/-- The tautological cocycle of degree one on the classifying space of an abelian group: the element
on an edge. -/
def edgeCocycle : (coboundary (Discrete (Multiplicative A)) A 1).ker :=
  ⟨fun x => (Simplex.edge x 0 1 (by decide)).as.toAdd, AddMonoidHom.mem_ker.2 (funext fun x => by
    have h : (Simplex.edge x 0 1 (by decide)).as.toAdd + (Simplex.edge x 1 2 (by decide)).as.toAdd =
        (Simplex.edge x 0 2 (by decide)).as.toAdd :=
      Discrete.eq_of_hom (Simplex.triangle x (by decide) (by decide))
    simp only [coboundary, AddMonoidHom.mk'_apply]
    rw [Fin.sum_univ_three]
    change (1 : ℤ) • (Simplex.edge x 1 2 (by decide)).as.toAdd +
      (-1 : ℤ) • (Simplex.edge x 0 2 (by decide)).as.toAdd +
        (1 : ℤ) • (Simplex.edge x 0 1 (by decide)).as.toAdd = 0
    rw [← h, one_smul, one_smul, neg_one_smul]
    abel)⟩

/-- **Multiplication by `k`** on the group `A` multiplies the tautological class of `H¹(BA, A)` by
`k`. -/
theorem map_edgeCocycle (k : ℕ) :
    classifyingCohomology.map
        { toFunctor := Discrete.monoidalFunctor (powMonoidHom k : Multiplicative A →* _) } A 1
        (classifyingCohomology.mk (edgeCocycle A)) =
      k • classifyingCohomology.mk (edgeCocycle A) :=
  (congrArg classifyingCohomology.mk (Subtype.ext (funext fun _ => toAdd_pow _ k))).trans
    (map_nsmul _ k _)

/-- **The tautological class** is the identity homomorphism of the group `A`. -/
theorem discreteCohomologyEquiv_edgeCocycle (a : Multiplicative A) :
    (H1IsoOfIsTrivial (trivialModule.{w, 0} A (Multiplicative A))).hom
        (discreteCohomologyEquiv.{w, 0} A (Multiplicative A) 1
          (classifyingCohomology.mk (edgeCocycle A))) (Additive.ofMul a) =
      ULift.up a.toAdd := by
  rw [← kInvariantPullback_identity, kInvariantPullback_one.{w, 0, w, 0}]
  exact congrArg (fun h => ULift.up (Multiplicative.toAdd h)) (show 1⁻¹ * a = a by group)

/-- **The tautological class** is pulled back along the map `BG → BA` of a homomorphism `φ : G → A`
to `φ` itself. -/
theorem kInvariantPullback_edgeCocycle (φ : G →* Multiplicative A) (g : G) :
    (H1IsoOfIsTrivial (trivialModule.{w, t} A G)).hom
        (kInvariantPullback.{w, 0, w, t} { toFunctor := Discrete.monoidalFunctor φ }
          (classifyingCohomology.mk (edgeCocycle A))) (Additive.ofMul g) =
      ULift.up (φ g).toAdd := by
  rw [kInvariantPullback_one.{w, 0, w, t}]
  exact congrArg (fun h => ULift.up (φ h).toAdd) (show (1 : G)⁻¹ * g = g by group)

end Tautological

section Tensorators

open DeltaCategory

variable {A : Type w} [AddCommGroup A] {G : Type (max w t)} [Group G]

variable (A) in
/-- The tautological cocycle of degree two on `K(A, 2)`, the classifying space of the categorical
group with one object and the automorphisms `A`: the automorphism that a triangle is. -/
def triangleCocycle : (coboundary (DeltaCategory PUnit.{1} (Multiplicative A)) A 2).ker :=
  ⟨fun x => (scalar (x.triangle (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide))).toAdd, AddMonoidHom.mem_ker.2 (funext fun x => by
      let f {i j l : Fin 4} (p : i ≤ j) (q : j ≤ l) : A := (scalar (Simplex.triangle x p q)).toAdd
      have h₀₁ : (0 : Fin 4) ≤ 1 := by decide
      have h₁₂ : (1 : Fin 4) ≤ 2 := by decide
      have h₂₃ : (2 : Fin 4) ≤ 3 := by decide
      have h := congrArg (fun f => (scalar f).toAdd) (Simplex.triangle_assoc x h₀₁ h₁₂ h₂₃)
      simp only [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_associator_hom,
        one_mul, toAdd_mul] at h
      simp only [coboundary, AddMonoidHom.mk'_apply]
      rw [Fin.sum_univ_four]
      change (1 : ℤ) • f h₁₂ h₂₃ + (-1 : ℤ) • f (h₀₁.trans h₁₂) h₂₃ +
        (1 : ℤ) • f h₀₁ (h₁₂.trans h₂₃) + (-1 : ℤ) • f h₀₁ h₁₂ = 0
      rw [one_smul, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_zero.2 h.symm]
      abel)⟩

/-- **The tautological class** of `H²(K(A, 2), A)` is pulled back along a functor to the class of
the cocycle of its tensorators. -/
theorem exists_kInvariantPullback_triangleCocycle
    (L : MonoidalFunctor (Discrete G) (DeltaCategory PUnit.{1} (Multiplicative A))) :
    ∃ z : cocycles₂ (trivialModule.{w, t} A G),
      kInvariantPullback.{w, w, 0, t} L (classifyingCohomology.mk (triangleCocycle A)) = H2π _ z ∧
        ∀ g h : G, z (g, h) = ULift.up (scalar (μ L.toFunctor ⟨g⟩ ⟨h⟩)).toAdd := by
  obtain ⟨z, hL, hz⟩ := exists_kInvariantPullback_eq.{w, w, 0, t} L (triangleCocycle A)
  refine ⟨(isoCocycles₂ _).hom z, hL.trans (by simp [H2π]), fun g h => ?_⟩
  refine (congrFun (ConcreteCategory.congr_hom
    (isoCocycles₂_hom_comp_i (trivialModule.{w, t} A G)) z) (g, h)).trans ((hz ![g, h]).trans ?_)
  have hs {a b c : G} (p : a * b = c) :
      scalar (compTo (functorFamily L) p) = scalar (μ L.toFunctor ⟨a⟩ ⟨b⟩) := by
    subst p
    rw [compTo_rfl]
    rfl
  let P := Fin.partialProd ![g, h]
  exact congrArg (fun a => ULift.up (Multiplicative.toAdd a))
    ((hs (show (P 0)⁻¹ * P 1 * ((P 1)⁻¹ * P 2) = (P 0)⁻¹ * P 2 by group)).trans
      (congrArg₂ (fun a b => scalar (μ L.toFunctor ⟨a⟩ ⟨b⟩)) (Fin.partialProd_right_inv ![g, h] 0)
        (Fin.partialProd_right_inv ![g, h] 1)))

/-- Every class of degree two of a group is the pullback of the tautological class. -/
theorem exists_kInvariantPullback_triangleCocycle_eq
    (y : groupCohomology (trivialModule.{w, t} A G) 2) :
    ∃ L : MonoidalFunctor (Discrete G) (DeltaCategory PUnit.{1} (Multiplicative A)),
      kInvariantPullback.{w, w, 0, t} L (classifyingCohomology.mk (triangleCocycle A)) = y := by
  induction y using H2_induction_on with | h z => ?_
  have hz (g h k : G) : z (h, k) + z (g, h * k) = z (g, h) + z (g * h, k) :=
    ((mem_cocycles₂_iff z).1 z.2 g h k).symm.trans (add_comm _ _)
  let L := cocycleFunctor (fun p : G × G => Multiplicative.ofAdd (z p).down)
    fun g h k => congrArg (fun a => Multiplicative.ofAdd (ULift.down a)) (hz g h k)
  obtain ⟨z', h', hz'⟩ := exists_kInvariantPullback_triangleCocycle.{w, t} L
  exact ⟨L, h'.trans (congrArg _ (cocycles₂_ext hz'))⟩

/-- **The tensorators matter**: two functors from the group of order two with the same objects pull
the tautological class back to different classes. -/
theorem exists_kInvariantPullback_ne :
    ∃ L L' : MonoidalFunctor (Discrete (Multiplicative (ZMod 2)))
      (DeltaCategory PUnit.{1} (Multiplicative (ZMod 2))), (∀ g, L.obj g = L'.obj g) ∧
        kInvariantPullback.{0, 0, 0, 0} L (classifyingCohomology.mk (triangleCocycle (ZMod 2))) ≠
          kInvariantPullback.{0, 0, 0, 0} L' (classifyingCohomology.mk (triangleCocycle _)) := by
  let L := cocycleFunctor (fun p => signPairing p.1 p.2) (by decide)
  let L' := cocycleFunctor (fun _ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
    (1 : Multiplicative (ZMod 2))) fun _ _ _ => rfl
  obtain ⟨z, h, e⟩ := exists_kInvariantPullback_triangleCocycle.{0, 0} L
  obtain ⟨z', h', e'⟩ := exists_kInvariantPullback_triangleCocycle.{0, 0} L'
  refine ⟨L, L', fun _ => rfl, fun H => ?_⟩
  obtain ⟨b, hb⟩ := (H2π_eq_iff z z').1 (h.symm.trans (H.trans h'))
  have key (x y : Multiplicative (ZMod 2)) :
      (b y).down - (b (x * y)).down + (b x).down = (signPairing x y).toAdd := by
    refine (congrArg ULift.down (congrFun hb (x, y))).trans ?_
    change (z (x, y) - z' (x, y)).down = _
    rw [e, e']
    exact sub_zero _
  exact (by decide : ∀ a c : ZMod 2, c - c + c = 0 → a - c + a = 1 → False) _ _ (key 1 1)
    (key (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))

end Tensorators

section Obstruction

variable {K : Type u} [Category.{u} K] [MonoidalCategory K] [IsCategoricalGroup K]

attribute [local instance] commGroupAutUnit groupSkeleton

/-- The coefficients of a categorical group that acts trivially on the automorphisms of its unit. -/
def unitAutModuleIso (h : ∀ (x : Skeleton K) (a : Aut (𝟙_ K)), conjHom x a = a) :
    unitAutModule K ≅ trivialModule.{u, 0} (Additive (Aut (𝟙_ K))) (Skeleton K) :=
  Rep.mkIso (.mk (ULift.moduleEquiv.symm : Additive (Aut (𝟙_ K)) ≃ₗ[ULift.{u} ℤ] _) fun x =>
    LinearMap.ext fun a => congrArg ULift.up (congrArg Additive.ofMul (h x a.toMul)))

/-- A change of coefficients commutes with the pullback along a homomorphism. -/
theorem map_resFunctor_map {k G H : Type u} [CommRing k] [Group G] [Group H] (ρ : G →* H)
    {U V : Rep.{u} k H} (i : U ⟶ V) (n : ℕ) :
    map (MonoidHom.id H) i n ≫ map ρ (𝟙 (Rep.res ρ V)) n =
      map ρ (𝟙 (Rep.res ρ U)) n ≫ map (MonoidHom.id G) ((Rep.resFunctor ρ).map i) n := by
  have h := groupCohomology.map_comp (MonoidHom.id H) ρ (A := U) i (𝟙 (Rep.res ρ V)) n
  have h' := groupCohomology.map_comp ρ (MonoidHom.id G) (𝟙 (Rep.res ρ U))
    ((Rep.resFunctor ρ).map i) n
  exact h.symm.trans ((groupCohomology.map_congr rfl rfl n).trans h')

/-- **The obstruction class** `ρ^*(φ)` of a homomorphism `ρ : G → π₁(K)`.  If the group `π₁(K)` of
isomorphism classes acts trivially on the automorphisms of the unit, it is the pullback along `ρ` of
one class `φ` of `π₁(K)` with values in these automorphisms. -/
theorem exists_obstructionClass_eq (h : ∀ (x : Skeleton K) (a : Aut (𝟙_ K)), conjHom x a = a) :
    ∃ φ : classifyingCohomology (Discrete (Skeleton K)) (Additive (Aut (𝟙_ K))) 3,
      ∀ {G : Type u} [Group G] (ρ : G →* Skeleton K),
        map (MonoidHom.id G) ((Rep.resFunctor ρ).map (unitAutModuleIso h).hom) 3
            (obstructionClass ρ) =
          kInvariantPullback.{u, 0, u, 0} { toFunctor := Discrete.monoidalFunctor ρ } φ := by
  refine ⟨(discreteCohomologyEquiv.{u, 0} _ _ 3).symm
    (map (MonoidHom.id _) (unitAutModuleIso h).hom 3 (sinhClass K)), fun {G} _ ρ => ?_⟩
  rw [kInvariantPullback_homomorphism.{u, 0}, AddEquiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (map_resFunctor_map ρ (unitAutModuleIso h).hom 3)
    (sinhClass K)).symm

/-- So, for a trivial action, `ρ` has a lift to `K` exactly if the pullback of that class along `ρ`
vanishes. -/
theorem exists_nonempty_lift_iff (h : ∀ (x : Skeleton K) (a : Aut (𝟙_ K)), conjHom x a = a) :
    ∃ φ : classifyingCohomology (Discrete (Skeleton K)) (Additive (Aut (𝟙_ K))) 3,
      ∀ {G : Type u} [Group G] (ρ : G →* Skeleton K), Nonempty (Lift ρ) ↔
        kInvariantPullback.{u, 0, u, 0} { toFunctor := Discrete.monoidalFunctor ρ } φ = 0 := by
  obtain ⟨φ, hφ⟩ := exists_obstructionClass_eq h
  refine ⟨φ, fun {G} _ ρ => ?_⟩
  let e := (groupCohomology.functor _ G 3).mapIso ((Rep.resFunctor ρ).mapIso (unitAutModuleIso h))
  have hinj : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [nonempty_lift_iff_obstructionClass_eq_zero, ← hφ ρ]
  exact (map_eq_zero_iff e.hom.hom hinj).symm

end Obstruction

section LocalCoefficients

open Simplicial

variable {K : Type u} [Category.{u} K] [MonoidalCategory K] [IsCategoricalGroup K]
  {A G : Type u} [AddCommGroup A] [Group G]

attribute [local instance] commGroupAutUnit groupSkeleton

/-- The coboundary of the cochains of `BK` with values in a module `M` over the group `π₁(K)` of
isomorphism classes: the value at the first face is moved by the class of the first edge. -/
def localCoboundary (M : Rep.{u} (ULift.{u} ℤ) (Skeleton K)) (n : ℕ) :
    ((classifyingSSet K) _⦋n⦌ → M) →+ ((classifyingSSet K) _⦋n + 1⦌ → M) :=
  AddMonoidHom.mk'
    (fun c x => M.ρ (toSkeleton (Simplex.edge x 0 1 (Fin.zero_le 1)))
        (c ((classifyingSSet K).δ 0 x)) +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • c ((classifyingSSet K).δ i.succ x))
    fun c c' => funext fun x => by
      simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      abel

/-- The homomorphism `G → π₁(K)` of a functor `L : G → K`. -/
def classHom (L : MonoidalFunctor (Discrete G) K) : G →* Skeleton K where
  toFun g := toSkeleton (L.obj ⟨g⟩)
  map_one' := congr_toSkeleton_of_iso (Functor.Monoidal.εIso L.toFunctor).symm
  map_mul' g h := (congr_toSkeleton_of_iso (Functor.Monoidal.μIso L.toFunctor ⟨g⟩ ⟨h⟩).symm).trans
    (Skeleton.toSkeleton_tensorObj _ _)

/-- The isomorphism classes of the categorical group of a group `Q` are the elements of `Q`. -/
def classElement (Q : Type u) [Group Q] : Skeleton (Discrete Q) →* Q where
  toFun := Quotient.lift Discrete.as fun _ _ ⟨e⟩ => Discrete.eq_of_hom e.hom
  map_one' := rfl
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quotient.lift Discrete.as _) (Skeleton.toSkeleton_tensorObj a b).symm

/-- The cochain of `G` whose value at `(g₁, …, gₙ)` is that of `c` at the image of the simplex with
vertices `1, g₁, g₁ g₂, …`. -/
def localRestriction {M : Rep.{u} (ULift.{u} ℤ) (Skeleton K)} (L : MonoidalFunctor (Discrete G) K)
    {n : ℕ} (c : (classifyingSSet K) _⦋n⦌ → M) : (Fin n → G) → Rep.res (classHom L) M :=
  fun g => c (Simplex.map L (discreteSimplex (Fin.partialProd g)))

/-- A sign acts on a module as an integer. -/
theorem neg_one_pow_smul {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (i : ℕ) (v : V) :
    (-1 : R) ^ i • v = (-1 : ℤ) ^ i • v := by
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem d_localRestriction {M : Rep.{u} (ULift.{u} ℤ) (Skeleton K)}
    (L : MonoidalFunctor (Discrete G) K) {n : ℕ} (c : (classifyingSSet K) _⦋n⦌ → M) :
    inhomogeneousCochains.d (Rep.res (classHom L) M) n (localRestriction L c) =
      localRestriction L (localCoboundary M n c) := by
  funext g
  have h₀ : discreteSimplex (Fin.partialProd fun i => g i.succ) =
      (classifyingSSet (Discrete G)).δ 0 (discreteSimplex (Fin.partialProd g)) :=
    simplex_discrete_ext fun i j _ => by
      change _ = (Fin.partialProd g ((0 : Fin (n + 2)).succAbove i))⁻¹ *
        Fin.partialProd g ((0 : Fin (n + 2)).succAbove j)
      rw [Fin.zero_succAbove, Fin.zero_succAbove, Fin.partialProd_succ', Fin.partialProd_succ']
      simp only [discreteSimplex, Fin.tail_def]
      group
  have hj : ∀ j : Fin (n + 1), discreteSimplex (Fin.partialProd (j.contractNth (· * ·) g)) =
      (classifyingSSet (Discrete G)).δ j.succ (discreteSimplex (Fin.partialProd g)) := fun j => by
    rw [Fin.partialProd_contractNth]
    rfl
  erw [inhomogeneousCochains.d_hom_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · exact congrArg₂ (fun a b => M.ρ a b)
      (congrArg (fun a => toSkeleton (L.obj ⟨a⟩)) (Fin.partialProd_right_inv g 0).symm)
      (congrArg (fun y => c (Simplex.map L y)) h₀)
  · exact Eq.trans (congrArg _ (congrArg (fun y => c (Simplex.map L y)) (hj j)))
      (@neg_one_pow_smul _ M _ _ M.hV2 _ _)

/-- **The pullback with coefficients on which `π₁(K)` acts**: the class in `Hⁿ(G; M)` that a cocycle
of `BK` gives along a functor `L : G → K`. -/
def localPullback {M : Rep.{u} (ULift.{u} ℤ) (Skeleton K)} (L : MonoidalFunctor (Discrete G) K)
    {n : ℕ} : (localCoboundary M n).ker →+ groupCohomology (Rep.res (classHom L) M) n :=
  AddMonoidHom.mk' (fun c => π _ n (cocyclesMk (localRestriction L c.1) (by
      rw [d_localRestriction, AddMonoidHom.mem_ker.1 c.2]; rfl)))
    fun a b => by
      rw [← map_add]
      refine congrArg _ ((ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance ?_)
      rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]
      rfl

/-- Coboundaries are pulled back to zero. -/
theorem localPullback_coboundary {M : Rep.{u} (ULift.{u} ℤ) (Skeleton K)}
    (L : MonoidalFunctor (Discrete G) K) {n : ℕ} {c : (localCoboundary M (n + 1)).ker}
    (hc : c.1 ∈ (localCoboundary M n).range) : localPullback L c = 0 := by
  obtain ⟨b, hb⟩ := hc
  refine (TrivialCup.π_eq_zero_iff _).2 ?_
  rw [CochainComplex.prev_nat_succ]
  refine ⟨localRestriction L b,
    (ModuleCat.mono_iff_injective (iCocycles _ (n + 1))).1 inferInstance ?_⟩
  rw [iCocycles_mk]
  refine (ConcreteCategory.congr_hom
    ((inhomogeneousCochains (Rep.res (classHom L) M)).toCycles_i n (n + 1)) _).trans ?_
  rw [inhomogeneousCochains.d_def, d_localRestriction, hb]

/-- A cocycle with trivial coefficients, as one with coefficients in the trivial module. -/
def trivialCocycle {n : ℕ} (c : (coboundary K A n).ker) :
    (localCoboundary (trivialModule.{u, 0} A (Skeleton K)) n).ker :=
  ⟨fun x => ULift.up (c.1 x), funext fun x => by
    refine Eq.trans ?_ (congrArg (ULift.up.{0} (α := A)) (congrFun (AddMonoidHom.mem_ker.1 c.2) x))
    simp only [localCoboundary, coboundary, AddMonoidHom.mk'_apply]
    rw [Fin.sum_univ_succ (f := fun i : Fin (n + 2) =>
      (-1 : ℤ) ^ (i : ℕ) • c.1 ((classifyingSSet K).δ i x))]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    apply ULift.down_injective
    refine ULift.add_down.trans (congrArg₂ (· + ·) rfl ?_)
    exact map_sum (AddEquiv.ulift (α := A)) _ _⟩

/-- Every class of a group is given by one cocycle, whose pullback along each homomorphism `ρ` is
the class pulled back along `ρ`. -/
theorem exists_localPullback_eq_map {Q : Type u} [Group Q] {N : Rep.{u} (ULift.{u} ℤ) Q} {n : ℕ}
    (y : groupCohomology N n) :
    ∃ φ : (localCoboundary (Rep.res (classElement Q) N) n).ker,
      ∀ {G : Type u} [Group G] (ρ : G →* Q),
        localPullback { toFunctor := Discrete.monoidalFunctor ρ } φ =
          map ρ (𝟙 (Rep.res ρ N)) n y := by
  induction y using groupCohomology_induction_on with | h z => ?_
  let φ : (classifyingSSet (Discrete Q)) _⦋n⦌ → Rep.res (classElement Q) N :=
    fun x => iCocycles N n z (barEquiv n x)
  have hφ : localCoboundary (Rep.res (classElement Q) N) n φ = 0 := by
    let I : MonoidalFunctor (Discrete Q) (Discrete Q) := { toFunctor := 𝟭 (Discrete Q) }
    have h : localRestriction I φ = iCocycles N n z := funext fun g =>
      congrArg (iCocycles N n z) (funext fun i => Fin.partialProd_right_inv g i)
    have hd : localRestriction I (localCoboundary (Rep.res (classElement Q) N) n φ) = 0 :=
      (d_localRestriction I φ).symm.trans ((congrArg _ h).trans (TrivialCup.d_iCocycles z))
    funext x
    exact Eq.trans (congrArg _ (simplex_discrete_ext fun i j p => edge_eq_partialProd x p))
      (congrFun hd (barEquiv (n + 1) x))
  refine ⟨⟨φ, hφ⟩, fun {G} _ ρ => ?_⟩
  refine Eq.trans (congrArg (π (Rep.res ρ N) n) ?_)
    (ConcreteCategory.congr_hom (π_map ρ (𝟙 (Rep.res ρ N)) n) z).symm
  refine (ModuleCat.mono_iff_injective (iCocycles (Rep.res ρ N) n)).1 inferInstance ?_
  refine (iCocycles_mk _ _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap ρ (𝟙 (Rep.res ρ N))) n) z).symm)
  exact funext fun g =>
    congrArg (iCocycles N n z) (funext fun i => congrArg ρ (Fin.partialProd_right_inv g i))

/-- **One pullback for all coefficients.**  With trivial coefficients `localPullback` is
`kInvariantPullback`.  Along a homomorphism `ρ : G → π₁(C)` to the isomorphism classes of a
categorical group `C` it sends one class `φ(C)`, with values in the automorphisms `π₂(C)` of the
unit, on which `π₁(C)` acts, to the obstruction `ρ^*(φ(C))`.  This vanishes exactly if `ρ` has a
lift. -/
theorem localPullback_eq (C : Type u) [Category.{u} C] [MonoidalCategory C] [IsCategoricalGroup C] :
    (∀ (L : MonoidalFunctor (Discrete G) K) {n : ℕ} (c : (coboundary K A n).ker),
      localPullback L (trivialCocycle c) =
        kInvariantPullback.{u, u, u, 0} L (classifyingCohomology.mk c)) ∧
    ∃ φ : (localCoboundary (Rep.res (classElement (Skeleton C)) (unitAutModule C)) 3).ker,
      ∀ {G : Type u} [Group G] (ρ : G →* Skeleton C),
        localPullback { toFunctor := Discrete.monoidalFunctor ρ } φ = obstructionClass ρ ∧
          (obstructionClass ρ = 0 ↔ Nonempty (Lift ρ)) := by
  obtain ⟨φ, hφ⟩ := exists_localPullback_eq_map (sinhClass C)
  exact ⟨fun _ _ _ => rfl, φ, fun ρ => ⟨hφ ρ, (nonempty_lift_iff_obstructionClass_eq_zero ρ).symm⟩⟩

end LocalCoefficients

/-- A class of the group of isomorphism classes comes back along the homomorphism of groups. -/
theorem exists_kInvariantPullback_eq_map {Q : Type (max w t)} [Group Q] (χ : Skeleton K →* Q)
    {n : ℕ} (y : groupCohomology (trivialModule.{w, t} A Q) n) :
    ∃ κ : classifyingCohomology K A n, ∀ φ : G →* Q,
      (∀ g, χ (toSkeleton (L.obj ⟨g⟩)) = φ g) →
        kInvariantPullback.{w, v, u, t} L κ = map φ (𝟙 (trivialModule.{w, t} A G)) n y := by
  induction y using groupCohomology_induction_on with | h z => ?_
  exact ⟨_, fun φ hφ => kInvariantPullback_inflatedCocycle L hφ z⟩

/-- A lift of braided autoequivalences that pulls a class of degree four back to a non-zero one. -/
theorem exists_kInvariantPullback_ne_zero :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier)
      (κ : classifyingCohomology (BraidedAutGroupoid ℂ C.carrier) (Additive ℂˣ) 4)
      (G : Type 1) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier)),
      kInvariantPullback.{0, 0, 1, 1} L κ ≠ 0 := by
  obtain ⟨κ, L, h⟩ := SignLines.exists_kInvariantPullback_ne_zero
  exact ⟨_, _, κ, _, _, L, h⟩

/-- The pulled back k-invariant vanishes exactly when there is an extension with the lift `L`, and
then these extensions are a torsor under the third cohomology. -/
theorem exists_kInvariant_torsor {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) :
    ∃ κ, IsFourthKInvariant C κ ∧ ∀ {G : Type (max w t)} [Group G] [Finite G]
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)),
      (Nonempty (LiftedExtension L) ↔ kInvariantPullback.{w, w, w + 1, t} L κ = 0) ∧
        (kInvariantPullback.{w, w, w + 1, t} L κ = 0 →
          ∃ T : AddTorsor (groupCohomology (trivialUnitsModule.{w, t} k G) 3)
              (Quot (LiftedExtension.IsEquivalent (L := L))),
            ∀ (c : groupCohomology (trivialUnitsModule.{w, t} k G) 3) (E E' : LiftedExtension L),
              T.vadd c (Quot.mk _ E) = Quot.mk _ E' ↔ LiftedExtension.IsTwist c E E') := by
  obtain ⟨κ, hκ, h⟩ := exists_kInvariant_obstructions.{w, t} hC
  exact ⟨κ, (hκ κ).2 rfl, fun L => ⟨(h L).2,
    fun h0 => FurtherTheory.CrossedTwist.exists_addTorsor_isTwist hC ((h L).2.2 h0)⟩⟩

end FurtherTheory.FourthInvariant.PullbackSanity

end
