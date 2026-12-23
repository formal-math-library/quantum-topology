import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiscretePoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DoubledLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ParabolicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TrivialQuotients
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.QuotientStack.Sanity
import Mathlib.Algebra.CharP.Two
import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# Tests of the quotients of varieties by affine algebraic groups

* The quotient of a scheme by a group scheme is algebraic if and only if the group is affine and
  smooth, and the scheme is separated and of finite type. A group scheme of finite type is smooth if
  it is geometrically reduced, that is, a variety.
* The quotient of the affine line by the multiplicative group, the quotient of the general linear
  group by two groups of triangular block matrices, and the quotient stack of the closure of a braid
  are algebraic.
* An affine algebraic group has finitely many points with values in a finite algebra, and its points
  with values in a quotient by an ideal with square zero have lifts. So infinite constant groups,
  and the square roots of unity in characteristic two, are none.
* A variety has finitely many points with values in a finite field. So the space of all sequences
  and an infinite discrete set of points are none.
* A point of a variety with values in a reduced algebra is determined by its value in a larger
  algebra. So the line with two origins is none.
* A variety has one point with values in the zero ring. So a constant functor with two values is
  none.
-/

namespace WebsterWilliamson.QuotientStack.IsAlgebraic.Sanity

open AlgebraicGeometry CategoryTheory Opposite QuotientStack.Sanity

noncomputable section

variable {k : Type} [Field k]

theorem hom_of_hom (P : MorphismProperty Scheme.{0}) [P.IsStableUnderComposition]
    {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (hf : P f.left) (h : P Y.hom) : P X.hom := by
  rw [← Over.w f]
  exact P.comp_mem _ _ hf h

variable (G X : Over (Spec (.of k))) [GrpObj G] [ModObj G X]

/-- The quotient of a scheme by a group scheme is algebraic if and only if the group is affine and
smooth, and the scheme is separated and of finite type. -/
theorem isAlgebraic_schemeQuotient_iff : (schemeQuotient G X).IsAlgebraic ↔
    (IsAffine G.left ∧ Smooth G.hom) ∧
      LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom := by
  constructor
  · rintro ⟨⟨G', h₁, h₂, ⟨e⟩⟩, ⟨X', h₃, h₄, h₅, ⟨e'⟩⟩⟩
    obtain ⟨i⟩ := nonempty_iso_of_points (X := G) (Y := G') e
    obtain ⟨j⟩ := nonempty_iso_of_points (X := X) (Y := X') e'
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
    have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
    exact ⟨⟨.of_isIso i.hom.left, hom_of_hom @Smooth i.hom inferInstance h₂⟩,
      hom_of_hom @LocallyOfFiniteType j.hom inferInstance h₃,
      hom_of_hom @QuasiCompact j.hom inferInstance h₄,
      hom_of_hom @IsSeparated j.hom inferInstance h₅⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
    exact ⟨⟨G, h₁, h₂, ⟨Iso.refl _⟩⟩, ⟨X, h₃, h₄, h₅, ⟨Iso.refl _⟩⟩⟩

/-- The quotient of a variety by an action of an affine algebraic group is algebraic. -/
theorem isAlgebraic_schemeQuotient [IsAffine G.left] [LocallyOfFiniteType G.hom]
    [GeometricallyReduced G.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] : (schemeQuotient G X).IsAlgebraic :=
  have : GrpObj (Over.mk G.hom) := ‹GrpObj G›
  (isAlgebraic_schemeQuotient_iff G X).2 ⟨⟨‹_›, smooth_of_grpObj G.hom⟩, ‹_›, ‹_›, ‹_›⟩

section Crossing

open Matrix

variable (k) {n : ℕ} (b c : Fin n → Fin n)

/-- The general linear group, with two groups of invertible upper triangular block matrices acting
on its two sides. -/
def crossing : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (parabolicSubgroup b A × parabolicSubgroup c A)
      map f := GrpCat.ofHom ((parabolicSubgroup.map b f.hom.toRingHom).prodMap
        (parabolicSubgroup.map c f.hom.toRingHom)) }
    { obj A := GL (Fin n) A
      map f := ↾GeneralLinearGroup.map f.hom.toRingHom }
    (fun A ↦
      { smul p g := (p.1.1 * g * p.2.1⁻¹ : GL (Fin n) A)
        one_smul g := by
          change (1 * g * 1⁻¹ : GL (Fin n) A) = g
          simp
        mul_smul p q g := by
          change (p.1.1 * q.1.1 * g * (p.2.1 * q.2.1)⁻¹ : GL (Fin n) A) =
            p.1.1 * (q.1.1 * g * q.2.1⁻¹) * p.2.1⁻¹
          group })
    (fun {A B} f p g ↦ (map_mul (GeneralLinearGroup.map f.hom.toRingHom) (p.1.1 * g) p.2.1⁻¹).trans
      (congrArg₂ _ (map_mul _ _ _) (map_inv _ _)))

/-- Its quotient by these groups is algebraic. -/
theorem isAlgebraic_crossing : (crossing k b c).IsAlgebraic := by
  obtain ⟨H, _, -, ⟨h⟩⟩ := parabolicSubgroup.exists_corepresentableBy ![b, c] k
  obtain ⟨A, -, _, ⟨h'⟩⟩ := parabolicSubgroup.exists_corepresentableBy
    (fun _ : Unit ↦ fun p : Fin n ↦ ⟨0, p.pos⟩) k
  exact .of_corepresentableBy
    (h.ofIso (NatIso.ofComponents (fun B ↦ (piFinTwoEquiv _).toIso) fun _ ↦ rfl))
    (h'.ofIso (NatIso.ofComponents (fun B ↦ Equiv.toIso
      { toFun g := (g ()).1
        invFun g _ := ⟨g, fun _ _ h ↦ absurd h (lt_irrefl _)⟩
        left_inv _ := rfl
        right_inv _ := rfl }) fun _ ↦ rfl))

end Crossing

variable (S : QuotientStack k) [S.IsAlgebraic]

/-- The functions on the group are a smooth algebra. -/
theorem exists_corepresentableBy_group : ∃ H : CommAlgCat.{0} k, Algebra.Smooth k H ∧
    Nonempty ((S.group ⋙ forget GrpCat).CorepresentableBy H) := by
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := IsAlgebraic.exists_group (S := S)
  obtain ⟨⟨H⟩, ⟨e'⟩⟩ := essImage_algSpec.2 hG
  refine ⟨H, ?_, ⟨(Functor.CorepresentableBy.coyoneda (op H)).ofIso
    (isoAlgSpec (Functor.CorepresentableBy.coyoneda (op H)) ≪≫
      Functor.isoWhiskerLeft _ (yoneda.mapIso e') ≪≫ e.symm)⟩⟩
  have : IsIso e'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e'.hom))
  have h : Smooth ((algSpec (.of k)).obj (op H)).hom := by
    rw [← Over.w e'.hom]
    exact smooth_comp e'.hom.left G.hom
  exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)

variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable {S} in
/-- The points of an affine algebraic group with values in the quotient by an ideal with square zero
have lifts. -/
theorem surjective_mapGroup (I : Ideal A) (hI : I ^ 2 = ⊥) :
    Function.Surjective (mapGroup (S := S) (Ideal.Quotient.mkₐ k I)) := by
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_corepresentableBy_group S
  intro g
  obtain ⟨f, rfl⟩ := e.homEquiv.surjective g
  obtain ⟨f', hf'⟩ := Algebra.FormallySmooth.comp_surjective k H I hI f.hom
  exact ⟨e.homEquiv (CommAlgCat.ofHom f'), (e.homEquiv_comp (CommAlgCat.ofHom
    (Ideal.Quotient.mkₐ k I)) _).symm.trans (congrArg e.homEquiv (CommAlgCat.hom_ext hf'))⟩

theorem finite_algHom (A B : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B]
    [Algebra k B] [Finite B] : Finite (A →ₐ[k] B) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k A).out
  exact .of_injective (fun f (a : s) ↦ f a) fun f g h ↦
    AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦ congrFun h ⟨a, ha⟩

/-- An affine algebraic group has finitely many points with values in a finite algebra. -/
theorem finite_group [Finite A] : Finite (S.Group A) := by
  obtain ⟨H, _, ⟨e⟩⟩ := exists_corepresentableBy_group S
  have := finite_algHom (k := k) H A
  exact .of_injective (fun g ↦ (e.homEquiv.symm (g : (S.group ⋙ forget GrpCat).obj (.of k A))).hom)
    fun g h hgh ↦ e.homEquiv.symm.injective (CommAlgCat.hom_ext hgh)

/-- A variety has finitely many points with values in a finite field. -/
theorem finite_points (K : Type) [Field K] [Algebra k K] [Finite K] : Finite (S.Points K) := by
  obtain ⟨X, hX, _, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  let T := (algSpec (.of k)).obj (op (.of k K))
  have : CompactSpace (Spec (.of k)) := inferInstance
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let 𝒰 := X.left.affineCover.finiteSubcover
  let U (i : 𝒰.I₀) : Over (Spec (.of k)) := Over.mk (𝒰.f i ≫ X.hom)
  have h (i) : Finite (T ⟶ U i) := by
    obtain ⟨⟨A⟩, ⟨e⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) :
      IsAffine (U i).left)
    have : Algebra.FiniteType k A := by
      have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
      have h : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
        rw [← Over.w e.hom]
        exact inferInstanceAs (LocallyOfFiniteType (e.hom.left ≫ 𝒰.f i ≫ X.hom))
      exact RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)
    have := finite_algHom (k := k) A K
    let F := (algSpec.fullyFaithful (R := .of k)).homEquiv (X := op (.of k K)) (Y := op A)
    exact .of_injective (fun f ↦ (F.symm (f ≫ e.inv)).unop.hom) fun f g h ↦
      (cancel_mono e.inv).1 (F.symm.injective (Quiver.Hom.unop_inj (CommAlgCat.hom_ext h)))
  have : Finite (T ⟶ X) := by
    refine .of_surjective (α := Σ i, T ⟶ U i) (fun g ↦ g.2 ≫ Over.homMk (𝒰.f g.1)) fun f ↦ ?_
    let x : Spec (.of K) := IsLocalRing.closedPoint K
    obtain ⟨y, hy⟩ := 𝒰.covers (f.left x)
    have hf : Set.range f.left ⊆ Set.range (𝒰.f (𝒰.idx (f.left x))) := by
      rintro _ ⟨z, rfl⟩
      obtain rfl : z = x := Subsingleton.elim (α := PrimeSpectrum K) _ _
      exact ⟨y, hy⟩
    exact ⟨⟨_, Over.homMk (IsOpenImmersion.lift _ f.left hf)
      ((IsOpenImmersion.lift_fac_assoc _ _ hf _).trans (Over.w f))⟩,
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  exact .of_equiv (T ⟶ X) (e.app (.of k K)).toEquiv.symm

variable {S} in
/-- A point of a variety with values in a reduced algebra is determined by its value in a larger
algebra. -/
theorem injective_mapPoint [_root_.IsReduced A] {f : A →ₐ[k] B} (hf : Function.Injective f) :
    Function.Injective (mapPoint (S := S) f) := by
  obtain ⟨X, -, -, hX, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  let T := (algSpec (.of k)).obj (op (.of k A))
  let i := Spec.map (CommRingCat.ofHom f.toRingHom)
  have : IsDominant i := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot f.toRingHom).1 hf).trans_le bot_le)⟩
  have : IsReduced (Spec (.of A)) := inferInstance
  intro x y hxy
  let x' : T ⟶ X := e.hom.app _ x
  let y' : T ⟶ X := e.hom.app _ y
  have h (z : S.Points A) : e.hom.app _ (mapPoint f z) =
      (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ (e.hom.app _ z : T ⟶ X) :=
    congr($(e.hom.naturality (CommAlgCat.ofHom f)) z)
  have h₁ := (h x).symm.trans ((congrArg (e.hom.app _) hxy).trans (h y))
  have h₂ : x'.left = y'.left := ext_of_isDominant_of_isSeparated (X := Spec (.of A)) X.hom
    ((Over.w x').trans (Over.w y').symm) i congr(($h₁).left)
  exact (e.app _).toEquiv.injective (Over.OverMorphism.ext h₂)

/-- A variety has exactly one point with values in the zero ring. -/
theorem nonempty_unique_points [Subsingleton A] : Nonempty (Unique (S.Points A)) := by
  obtain ⟨X, -, -, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  let T := (algSpec (.of k)).obj (op (.of k A))
  have : IsEmpty T.left := inferInstanceAs (IsEmpty (PrimeSpectrum A))
  let h := isInitialOfIsEmpty (X := T.left)
  let : Unique (T ⟶ X) := ⟨⟨Over.homMk (h.to _) (h.hom_ext _ _)⟩,
    fun _ ↦ Over.OverMorphism.ext (h.hom_ext _ _)⟩
  exact ⟨(show S.Points A ≃ (T ⟶ X) from (e.app (.of k A)).toEquiv).unique⟩

section Examples

variable (k)

open Polynomial in
/-- The quotient of the affine line by the multiplicative group is algebraic. -/
theorem isAlgebraic_lineStack : (lineStack k).IsAlgebraic := by
  obtain ⟨h⟩ := nonempty_corepresentableBy_splitTorus (k := k) Unit
  exact .of_corepresentableBy (S := lineStack k) (A := .of k k[X])
    (h.ofIso (NatIso.ofComponents (fun A ↦ (Equiv.funUnique Unit (A : Type)ˣ).toIso) fun _ ↦ rfl))
    (corepresentableByOfExistsUnique (F := forget (CommAlgCat k)) (X : k[X]) fun A (a : A) ↦
      ⟨CommAlgCat.ofHom (aeval a), aeval_X a, fun f hf ↦
        CommAlgCat.hom_ext (algHom_ext (hf.trans (aeval_X a).symm))⟩)

/-- The space of all sequences is no variety. -/
theorem not_isAlgebraic_sequences [Finite k] : ¬ (spaceStack (sequences k)).IsAlgebraic := fun _ ↦
  not_finite_iff_infinite.2 (inferInstance : Infinite (ℕ → k))
    (finite_points (spaceStack (sequences k)) k)

theorem infinite_locallyConstant (X I : Type) [TopologicalSpace X] [Nonempty X] [Infinite I] :
    Infinite (LocallyConstant X I) :=
  .of_injective (LocallyConstant.const X) fun _ _ h ↦
    DFunLike.congr_fun h (Classical.arbitrary X)

/-- An infinite discrete set of points is no variety. -/
theorem not_isAlgebraic_discretePoints [Finite k] (I : Type) [Infinite I] :
    ¬ (schemeStack (discretePoints k I)).IsAlgebraic := fun _ ↦
  let T := (algSpec (.of k)).obj (op (.of k k))
  have : Infinite (LocallyConstant T.left I) := infinite_locallyConstant (PrimeSpectrum k) I
  not_finite_iff_infinite.2 (.of_surjective _ (bijective_component (T := T)).2)
    (finite_points (schemeStack (discretePoints k I)) k)

open Polynomial in
/-- The line with two origins is no variety. -/
theorem not_isAlgebraic_doubledLine : ¬ (schemeStack (doubledLine k)).IsAlgebraic := fun _ ↦
  lineInclusion_ne k (injective_mapPoint (S := schemeStack (doubledLine k))
    (f := IsScalarTower.toAlgHom k k[X] (Localization.Away (X : k[X])))
    (IsLocalization.injective _ (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero X_ne_zero)))
    (Over.OverMorphism.ext (puncture_lineInclusion k)))

/-- A constant functor with two values is no variety. -/
theorem not_isAlgebraic_const :
    ¬ (spaceStack (k := k) ((Functor.const _).obj Bool)).IsAlgebraic := fun _ ↦ by
  obtain ⟨h⟩ := nonempty_unique_points (spaceStack (k := k) ((Functor.const _).obj Bool))
    (A := PUnit)
  exact Bool.false_ne_true ((h.uniq false).trans (h.uniq true).symm)

/-- An infinite constant group is no affine algebraic group. -/
theorem not_isAlgebraic_constantGroup [Finite k] (G : Type) [_root_.Group G] [Infinite G] :
    ¬ (pointQuotient (constantGroup k G)).IsAlgebraic := fun _ ↦
  not_finite_iff_infinite.2 (infinite_locallyConstant (PrimeSpectrum k) G)
    (finite_group (pointQuotient (constantGroup k G)) (A := k))

open Polynomial in
/-- The square roots of unity in characteristic two are no algebraic group. -/
theorem not_isAlgebraic_unityRoots [CharP k 2] :
    ¬ (pointQuotient (unityRoots k 2)).IsAlgebraic := by
  intro _
  let A := AdjoinRoot (X ^ 4 : k[X])
  let t : A := AdjoinRoot.root _
  have ht : t ^ 4 = 0 := (map_pow (AdjoinRoot.mk _) X 4).symm.trans AdjoinRoot.mk_self
  have ht' : t ^ 2 ≠ 0 := fun h ↦ by
    have h₁ : (X ^ 4 : k[X]) ∣ X ^ 2 := AdjoinRoot.mk_eq_zero.1 (by simpa [t] using h)
    have := (pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 h₁
    omega
  have : Nontrivial A := ⟨_, _, ht'⟩
  have : CharP A 2 := charP_of_injective_algebraMap (algebraMap k A).injective 2
  let I : Ideal A := Ideal.span {t ^ 2}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← pow_mul, ht, Ideal.span_singleton_eq_bot]
  have hu : (Ideal.Quotient.mk I (1 + t)) ^ 2 = 1 := by
    rw [← map_pow, CharTwo.add_sq, map_add, one_pow, map_one,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), add_zero]
  obtain ⟨⟨u, hu'⟩, h⟩ := surjective_mapGroup (S := pointQuotient (unityRoots k 2)) I hI
    (rootsOfUnity.mkOfPowEq _ hu)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 congr(($h).1.1))
  have h₁ : (u : A) ^ 2 = 1 := congrArg Units.val hu'
  have h₂ : (u : A) = 1 + t + c * t ^ 2 := by rw [hc]; ring
  refine ht' ?_
  have h₃ : (u : A) ^ 2 = 1 + t ^ 2 := by
    rw [h₂, CharTwo.add_sq, CharTwo.add_sq, mul_pow, ← pow_mul, ht]
    ring
  exact left_eq_add.1 (h₁.symm.trans h₃)

end Examples

end

end WebsterWilliamson.QuotientStack.IsAlgebraic.Sanity
