import Canon.RepresentationTheory.GeometricLanglands.Satake.Spherical
import Canon.RepresentationTheory.GeometricLanglands.Satake.Family
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Tactic.NormNum.Basic

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra

noncomputable section

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  {HN : Type u} [CommRing HN] [HopfAlgebra k HN]

/-- The point `t^ν` lies on its stratum `S^ν`.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
theorem tPow_mem_semiInfiniteOrbit (q : H →ₐc[k] HN) (ν : H →ₐc[k] LaurentPolynomial k) :
    (QuotientGroup.mk (tPow k H ν) : AffineGrassmannian k H k) ∈ loopSubgroupOrbit k H q ν :=
  ⟨1, by simp only [OneMemClass.coe_one, one_mul]⟩

/-- `S^ν` is `N(K)`-stable: `n ∈ N(K)`, `x ∈ S^ν` give `n · x ∈ S^ν`.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
theorem smul_mem_semiInfiniteOrbit (q : H →ₐc[k] HN) (ν : H →ₐc[k] LaurentPolynomial k)
    {n : LoopGroup k H k} (hn : n ∈ loopSubgroup k H q) {x : AffineGrassmannian k H k}
    (hx : x ∈ loopSubgroupOrbit k H q ν) : n • x ∈ loopSubgroupOrbit k H q ν := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨⟨n, hn⟩ * m, by simp only [MulAction.Quotient.smul_mk, smul_eq_mul, Subgroup.coe_mul,
    mul_assoc]⟩

/-- For `N = G` (`q = id`) the orbit `G(K) · t^ν` is all of `Gr_G`.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
theorem semiInfiniteOrbit_id (ν : H →ₐc[k] LaurentPolynomial k) :
    loopSubgroupOrbit k H (BialgHom.id k H) ν = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨⟨g * (tPow k H ν)⁻¹, g * (tPow k H ν)⁻¹, ?_⟩, ?_⟩
  · exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  · show QuotientGroup.mk (g * (tPow k H ν)⁻¹ * tPow k H ν) = _
    rw [inv_mul_cancel_right]

/-- For the trivial `N` (`q` the counit) the stratum is the single point `t^ν`.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
theorem semiInfiniteOrbit_counit (ν : H →ₐc[k] LaurentPolynomial k) :
    loopSubgroupOrbit k H (Bialgebra.counitBialgHom k H) ν = {QuotientGroup.mk (tPow k H ν)} := by
  ext x
  refine ⟨?_, fun hx => by
    rw [Set.mem_singleton_iff.mp hx]; exact tPow_mem_semiInfiniteOrbit k H _ ν⟩
  rintro ⟨⟨_, g, rfl⟩, rfl⟩
  have hg : g = 1 := Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
  simp only [hg, map_one, one_mul, Set.mem_singleton_iff]

/-- Agreement: `S^ν` is `Satake.Family`'s `semiInfiniteOrbit` (notion rt-con-semi-infinite-orbit),
the image of all of `N(K)` acting on `t^ν G(O)`.
Catalogue: rt-def-ind-group-scheme-n-orbit-stratification-gr. -/
theorem loopSubgroupOrbit_eq_semiInfiniteOrbit (q : H →ₐc[k] HN)
    (ν : H →ₐc[k] LaurentPolynomial k) :
    loopSubgroupOrbit k H q ν = semiInfiniteOrbit k H q ν := by
  ext x
  constructor
  · rintro ⟨⟨_, g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨_, g, rfl⟩, rfl⟩

end AlgebraicGeometry.AffineGrassmannian

namespace CategoryTheory.ShriekSheafFormalism

/-- An object of the model over `X`, a degree `ofAdd d` and a trace function. -/
abbrev SphModel (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def sphModelPull {X Y : Type} (f : X ⟶ Y) : SphModel Y →* SphModel X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def sphModelShift (X : Type) : ShiftMkCore (Discrete (SphModel X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by
      simp only [neg_zero, ofAdd_zero, one_mul]) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on `Type`. -/
def sphModel : ShriekSheafFormalism (Type) where
  D X := Discrete (SphModel X)
  hasShift X := hasShiftMk _ _ (sphModelShift X)
  pull f := Discrete.monoidalFunctor (sphModelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by
      simp only [id_apply, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff,
        finsum_cond_eq_left, Prod.mk.eta, Discrete.functor_obj_eq_as, Discrete.mk_as,
        Functor.id_obj])))

/-- For `K` with two points acting on a fixed point `0 ∈ X = {0, 1, 2}`, `δ̃_0 = 2·δ_0`
(`δ̃ = C_c(K)`), not `δ_0`.
Catalogue: rt-def-object-1-sph. -/
theorem averagedPoint_model :
    sphModel.averagedPoint (Fin 2) (↾fun _ => (0 : Fin 3)) =
      (⟨(1, fun z => if z = 0 then 2 else 0)⟩ : sphModel.D (Fin 3)) := by
  have hK : ∀ u : 𝟙_ (Type), {x : Fin 2 | (toUnit (Fin 2)) x = u} = Set.univ :=
    fun u => Set.eq_univ_of_forall fun _ => rfl
  have h2 : ∑ᶠ x ∈ (Set.univ : Set (Fin 2)), (1 : ℚ) = 2 := by
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype]; norm_num
  refine Discrete.ext (Prod.ext rfl (funext fun z => ?_))
  change ∑ᶠ p ∈ {p : 𝟙_ (Type) | (↾fun _ => (0 : Fin 3)) p = z},
      ∑ᶠ x ∈ {x : Fin 2 | (toUnit (Fin 2)) x = p}, (1 : ℚ) = if z = 0 then 2 else 0
  simp only [hK, h2]
  by_cases h : z = 0
  · subst h
    rw [if_pos rfl, show {p : 𝟙_ (Type) | (↾fun _ => (0 : Fin 3)) p = 0} = {PUnit.unit} from
      Set.ext fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, finsum_mem_singleton]
  · rw [if_neg h, show {p : 𝟙_ (Type) | (↾fun _ => (0 : Fin 3)) p = z} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hp => h hp.symm, finsum_mem_empty]

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (F : ShriekSheafFormalism C)

/-- For the trivial group `K = pt`, `δ̃_x ≅ δ_x = (i_x)_!ℚ`, in every formalism.
Catalogue: rt-def-object-1-sph. -/
theorem averagedPoint_unit {X : C} (x : 𝟙_ C ⟶ X) :
    Nonempty (F.averagedPoint (𝟙_ C) x ≅ (F.pushShriek x).obj (𝟙_ (F.D (𝟙_ C)))) :=
  ⟨(F.pushShriek x).mapIso (eqToIso (by rw [toUnit_unit]) ≪≫ (F.pushShriekId _).app _)⟩

omit [CartesianMonoidalCategory C] in
/-- The identity correspondence gives the identity functor, in every formalism.
Catalogue: rt-con-functor-ind-spec-sph-∞-2. -/
theorem pullPush_id (X : C) : Nonempty (F.pullPush (𝟙 X) (𝟙 X) ≅ 𝟭 (F.D X)) :=
  ⟨Functor.isoWhiskerRight (F.pullId X) (F.pushShriek (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
    F.pushShriekId X⟩

/-- Pulling back along `𝟙` and pushing to a point sums: `(d, φ) ↦ (d, φ 0 + φ 1)`.
Catalogue: rt-con-functor-ind-spec-sph-∞-2. -/
theorem pullPush_model (d : Multiplicative ℤ) (φ : Fin 2 → ℚ) :
    (sphModel.pullPush (𝟙 (Fin 2)) (↾fun _ => (0 : Fin 1))).obj ⟨(d, φ)⟩ =
      (⟨(d, fun _ => φ 0 + φ 1)⟩ : sphModel.D (Fin 1)) := by
  refine Discrete.ext (Prod.ext rfl (funext fun z => ?_))
  change ∑ᶠ x ∈ {x : Fin 2 | (↾fun _ => (0 : Fin 1)) x = z}, φ x = φ 0 + φ 1
  rw [Set.eq_univ_of_forall (s := {x : Fin 2 | (↾fun _ => (0 : Fin 1)) x = z})
    fun _ => Subsingleton.elim _ _, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_two]

omit [CartesianMonoidalCategory C] in
/-- With identity legs, `∇^{-,spec,∞/2} ≅ Δ_!𝟙`, in every formalism.
Catalogue: rt-def-object-spec-∞-2. -/
theorem nablaSpecSemiInfinite_id {R X : C} (Δ : R ⟶ X) :
    Nonempty (F.nablaSpecSemiInfinite Δ (𝟙 X) (𝟙 X) ≅ (F.pushShriek Δ).obj (𝟙_ (F.D R))) :=
  ⟨(Functor.isoWhiskerRight (F.pullId X) (F.pushShriek (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
    F.pushShriekId X).app _⟩

/-- The unit is `Δ_!𝟙`, the skyscraper at the diagonal point `0 ∈ {0, 1}`, not the constant
`𝟙` of the ambient space.
Catalogue: rt-def-object-spec-∞-2. -/
theorem nablaSpecSemiInfinite_model :
    sphModel.nablaSpecSemiInfinite (↾fun _ : Fin 1 => (0 : Fin 2)) (𝟙 (Fin 2)) (𝟙 (Fin 2)) =
      (⟨(1, fun y => if y = 0 then 1 else 0)⟩ : sphModel.D (Fin 2)) := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ x ∈ {x : Fin 2 | x = y},
      ∑ᶠ r ∈ {r : Fin 1 | (↾fun _ : Fin 1 => (0 : Fin 2)) r = x}, (1 : ℚ) =
        if y = 0 then 1 else 0
  rw [Set.ofPred_eq_eq_singleton, finsum_mem_singleton]
  by_cases h : y = 0
  · subst h
    rw [if_pos rfl, Set.eq_univ_of_forall (s := {r : Fin 1 | (↾fun _ : Fin 1 => (0 : Fin 2)) r = 0})
      fun _ => rfl, finsum_mem_univ, finsum_unique]
  · rw [if_neg h, show {r : Fin 1 | (↾fun _ : Fin 1 => (0 : Fin 2)) r = y} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hr => h hr.symm, finsum_mem_empty]

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGrassmannian

open CategoryTheory.ShriekSheafFormalism (sphModel SphModel)

/-- In the model, the stalk of `δ̃1` at `1 ∈ Gr_G` is the count `∑ᶠ_{G(O)} 1` of `C_c(G(O))`
(not `1`, as for `δ_1`, and not the count of `G(K)`).
Catalogue: rt-def-object-1-sph. -/
theorem deltaTildeOne_model_one (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (deltaTildeOne k H sphModel : Discrete (SphModel (AffineGrassmannian k H k))).as.2
      (QuotientGroup.mk (1 : LoopGroup k H k)) = ∑ᶠ _ : ArcGroup k H k, (1 : ℚ) := by
  change ∑ᶠ p ∈ {p : 𝟙_ (Type) | (↾fun _ => (QuotientGroup.mk (1 : LoopGroup k H k) :
      AffineGrassmannian k H k)) p = QuotientGroup.mk (1 : LoopGroup k H k)},
      ∑ᶠ g ∈ {g : ArcGroup k H k | (toUnit (ArcGroup k H k)) g = p}, (1 : ℚ) = _
  rw [show {p : 𝟙_ (Type) | (↾fun _ => (QuotientGroup.mk (1 : LoopGroup k H k) :
      AffineGrassmannian k H k)) p = QuotientGroup.mk (1 : LoopGroup k H k)} = {PUnit.unit} from
      Set.ext fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, finsum_mem_singleton,
    Set.eq_univ_of_forall (s := {g : ArcGroup k H k | (toUnit (ArcGroup k H k)) g = PUnit.unit})
      fun _ => rfl, finsum_mem_univ]

/-- In the model, `δ̃1` vanishes off the point `1 ∈ Gr_G`.
Catalogue: rt-def-object-1-sph. -/
theorem deltaTildeOne_model_ne (k H : Type) [CommRing k] [CommRing H] [HopfAlgebra k H]
    (z : AffineGrassmannian k H k) (hz : z ≠ QuotientGroup.mk (1 : LoopGroup k H k)) :
    (deltaTildeOne k H sphModel : Discrete (SphModel (AffineGrassmannian k H k))).as.2 z = 0 := by
  change ∑ᶠ p ∈ {p : 𝟙_ (Type) | (↾fun _ => (QuotientGroup.mk (1 : LoopGroup k H k) :
      AffineGrassmannian k H k)) p = z},
      ∑ᶠ g ∈ {g : ArcGroup k H k | (toUnit (ArcGroup k H k)) g = p}, (1 : ℚ) = 0
  rw [show {p : 𝟙_ (Type) | (↾fun _ => (QuotientGroup.mk (1 : LoopGroup k H k) :
      AffineGrassmannian k H k)) p = z} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hp => hz hp.symm, finsum_mem_empty]

end AlgebraicGeometry.AffineGrassmannian

namespace CategoryTheory.MonoidalColocalization

variable {A : Type*} [Category A] [MonoidalCategory A] {B : Type*} [Category B]
  [MonoidalCategory B]

/-- `𝟭 A` is coreflective, with right adjoint `𝟭 A`. -/
instance idCoreflective (A : Type*) [Category A] : Coreflective (𝟭 A) :=
  { R := 𝟭 A, adj := Adjunction.id }

/-- Every monoidal category is a monoidal colocalization of itself (`ren = non-ren = 𝟭`).
Catalogue: rt-con-ren-non-ren-adjunction-between-sphg-sph-non-ren-g. -/
theorem nonempty_refl (A : Type*) [Category A] [MonoidalCategory A] :
    Nonempty (MonoidalColocalization A A) :=
  ⟨{ ren := 𝟭 A, monoidal := inferInstanceAs (𝟭 A).Monoidal }⟩

/-- `ren` is fully faithful: the unit `𝟭 ⟶ non-ren ∘ ren` is an isomorphism.
Catalogue: rt-con-ren-non-ren-adjunction-between-sphg-sph-non-ren-g. -/
theorem isIso_unit (M : MonoidalColocalization A B) : IsIso (coreflectorAdjunction M.ren).unit :=
  inferInstance

/-- `non-ren` is monoidal: `non-ren(𝟙) ≅ 𝟙`.
Catalogue: rt-con-ren-non-ren-adjunction-between-sphg-sph-non-ren-g. -/
theorem nonRen_obj_unit (M : MonoidalColocalization A B) :
    Nonempty ((coreflector M.ren).obj (𝟙_ B) ≅ 𝟙_ A) :=
  ⟨(Functor.Monoidal.εIso _).symm⟩

/-- Exclusion: the two-object discrete monoidal category `ℤ/2` is not a monoidal colocalization
of the point, since a functor to the point is not full on two non-isomorphic objects.
Catalogue: rt-con-ren-non-ren-adjunction-between-sphg-sph-non-ren-g. -/
theorem isEmpty_discrete_zmod_two :
    IsEmpty (MonoidalColocalization (Discrete (Multiplicative (ZMod 2)))
      (Discrete (Multiplicative (ZMod 1)))) := by
  refine ⟨fun M => ?_⟩
  have h := Discrete.eq_of_hom (M.ren.preimage (eqToHom (Subsingleton.elim
    (α := Discrete (Multiplicative (ZMod 1)))
    (M.ren.obj ⟨Multiplicative.ofAdd 0⟩) (M.ren.obj ⟨Multiplicative.ofAdd 1⟩))))
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

end CategoryTheory.MonoidalColocalization

namespace AlgebraicGeometry.AffineGrassmannian

/-- `n ↦ -n` on `Discrete ℤ`. -/
def negEquiv : Discrete ℤ ≌ Discrete ℤ := Discrete.equivalence (Equiv.neg ℤ)

/-- `n ↦ n + 1` on `Discrete ℤ`. -/
def succEquiv : Discrete ℤ ≌ Discrete ℤ := Discrete.equivalence (Equiv.addRight 1)

/-- `Sat_{G,τ} = Sat ∘ τ` applies `τ` first: with `τ = −`, `Sat = +1`, `1 ↦ 0` (not `2`, `−2`).
Catalogue: rt-def-twisted-geometric-naive-satake-equivalences. -/
theorem twistedSatake_order : (twistedSatake negEquiv succEquiv).functor.obj ⟨1⟩ = ⟨0⟩ :=
  show (⟨-1 + 1⟩ : Discrete ℤ) = ⟨0⟩ from congrArg Discrete.mk (by norm_num)

/-- With `Sat = id`, `Sat_{G,τ}` is `τ`.
Catalogue: rt-def-twisted-geometric-naive-satake-equivalences. -/
theorem twistedSatake_refl {S : Type*} [Category S] (τ : S ≌ S) (X : S) :
    (twistedSatake τ CategoryTheory.Equivalence.refl).functor.obj X = τ.functor.obj X :=
  rfl

/-- `Sat^{nv}_{G,τ} = τ ∘ Sat^{nv}` applies `τ` last: with `τ = −`, `Sat^{nv} = +1`, `0 ↦ −1`.
Catalogue: rt-def-twisted-geometric-naive-satake-equivalences. -/
theorem twistedNaiveSatake_order :
    (twistedNaiveSatake negEquiv.functor succEquiv.functor).obj ⟨0⟩ = ⟨-1⟩ :=
  show (⟨-(0 + 1)⟩ : Discrete ℤ) = ⟨-1⟩ from congrArg Discrete.mk (by norm_num)

end AlgebraicGeometry.AffineGrassmannian

namespace UniversalEnvelopingAlgebra

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable (A : Type*) [CommRing A] (L : Type*) [LieRing L] [LieAlgebra A L]
  (V : Type*) [AddCommGroup V] [Module A V] [LieRingModule L V] [LieModule A L V]

/-- On generators, `(y ⊗ v) · u = yu ⊗ v − y ⊗ u·v`.
Catalogue: rt-con-free-harish-chandra-bimodules-f-r-functor. -/
theorem freeHarishChandraRight_ι_tmul (u : L) (y : UniversalEnvelopingAlgebra A L) (v : V) :
    (freeHarishChandraRight A L V (ι A u)).unop (y ⊗ₜ v) = (y * ι A u) ⊗ₜ v - y ⊗ₜ ⁅u, v⁆ := by
  rw [freeHarishChandraRight, lift_ι_apply]
  rfl

/-- The two actions commute: `(x · m) · u = x · (m · u)` on `m = y ⊗ v`.
Catalogue: rt-con-free-harish-chandra-bimodules-f-r-functor. -/
theorem freeHarishChandraRight_ι_smul (u : L) (x y : UniversalEnvelopingAlgebra A L) (v : V) :
    (freeHarishChandraRight A L V (ι A u)).unop (x • (y ⊗ₜ v)) =
      x • (freeHarishChandraRight A L V (ι A u)).unop (y ⊗ₜ v) := by
  simp only [TensorProduct.smul_tmul', freeHarishChandraRight_ι_tmul, smul_sub, smul_eq_mul,
    mul_assoc]

/-- A right action (composition order in `ᵐᵒᵖ`): on two generators,
`(y ⊗ v) · (uw) = yuw ⊗ v − yu ⊗ w·v − yw ⊗ u·v + y ⊗ w·(u·v)`.
Catalogue: rt-con-free-harish-chandra-bimodules-f-r-functor. -/
theorem freeHarishChandraRight_ι_mul_ι_tmul (u w : L) (y : UniversalEnvelopingAlgebra A L)
    (v : V) :
    (freeHarishChandraRight A L V (ι A u * ι A w)).unop (y ⊗ₜ v) =
      (y * ι A u * ι A w) ⊗ₜ v - (y * ι A u) ⊗ₜ ⁅w, v⁆ - (y * ι A w) ⊗ₜ ⁅u, v⁆ +
        y ⊗ₜ ⁅w, ⁅u, v⁆⁆ := by
  rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, freeHarishChandraRight_ι_tmul,
    map_sub, freeHarishChandraRight_ι_tmul, freeHarishChandraRight_ι_tmul]
  simp only [mul_assoc]
  abel

/-- Degenerate case: for the trivial `L`-action on `V` every `r ∈ U(L)` acts on the right by
`y ⊗ v ↦ yr ⊗ v`.
Catalogue: rt-con-free-harish-chandra-bimodules-f-r-functor. -/
theorem freeHarishChandraRight_tmul_of_trivial (htriv : ∀ (u : L) (v : V), ⁅u, v⁆ = 0)
    (r y : UniversalEnvelopingAlgebra A L) (v : V) :
    (freeHarishChandraRight A L V r).unop (y ⊗ₜ v) = (y * r) ⊗ₜ v := by
  let g : UniversalEnvelopingAlgebra A L →ₐ[A]
      (Module.End A (UniversalEnvelopingAlgebra A L ⊗[A] V))ᵐᵒᵖ :=
    { toFun := fun r => MulOpposite.op ((LinearMap.mulRight A r).rTensor V)
      map_one' := by
        simp only [LinearMap.mulRight_one, LinearMap.rTensor_id]
        rfl
      map_mul' := fun r s => by
        rw [← MulOpposite.op_mul, LinearMap.mulRight_mul, LinearMap.rTensor_comp,
          Module.End.mul_eq_comp]
      map_zero' := by
        simp only [LinearMap.mulRight_zero_eq_zero, LinearMap.rTensor_zero, MulOpposite.op_zero]
      map_add' := fun r s => by
        apply MulOpposite.unop_injective
        refine TensorProduct.ext' fun y v => ?_
        simp only [MulOpposite.unop_op, MulOpposite.unop_add, LinearMap.add_apply,
          LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_add, TensorProduct.add_tmul]
      commutes' := fun a => by
        apply MulOpposite.unop_injective
        refine TensorProduct.ext' fun y v => ?_
        simp only [Algebra.algebraMap_eq_smul_one, MulOpposite.unop_op, LinearMap.rTensor_tmul,
          LinearMap.mulRight_apply, Algebra.mul_smul_comm, mul_one, MulOpposite.unop_smul,
          MulOpposite.unop_one, LinearMap.smul_apply, Module.End.one_apply,
          TensorProduct.smul_tmul'] }
  have hfg : freeHarishChandraRight A L V = g := by
    refine hom_ext A ?_
    ext u : 1
    apply MulOpposite.unop_injective
    refine TensorProduct.ext' fun y v => ?_
    change (freeHarishChandraRight A L V (ι A u)).unop (y ⊗ₜ v) = (y * ι A u) ⊗ₜ v
    rw [freeHarishChandraRight_ι_tmul, htriv, TensorProduct.tmul_zero, sub_zero]
  rw [hfg]
  rfl

end UniversalEnvelopingAlgebra
