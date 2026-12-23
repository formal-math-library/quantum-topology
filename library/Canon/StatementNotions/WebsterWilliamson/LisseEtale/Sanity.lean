import Canon.Lemmas.AlgebraicGeometry.QuotientStack.Existence
import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FunctionSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesDense
import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Canon.StatementNotions.WebsterWilliamson.QuotientStack.Sanity
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Tests of the lisse-étale site

* For an algebraic quotient stack, the site is a dense subsite of the lisse-étale site of the
  algebraic stack over `F`, whose objects are all smooth schemes over it.
* Smoothness is that over the stack over `F`: the lifts can be taken linear over `F`.
* The objects over the point are the smooth affine schemes over `F`. Over the base field itself, the
  objects are the smooth points with values in the algebras of finite type. A closed point of the
  affine line is no object. The objects are of finite type, so the site is essentially small.
* The spectrum of the base field is an object over the quotient of a point by a group, if the group
  is smooth. It is one for the multiplicative group. Over the quotient by the roots of unity whose
  order is the characteristic, only the empty scheme is an object.
* The roots of unity are the automorphisms of the points in the quotient of the multiplicative group
  by its powers, too. This group is smooth, and the multiplicative group is an object there.
* For a smooth affine group the objects are enough: a smooth map to the quotient stack, given by a
  torsor with an equivariant map to the space, is an object on an étale covering.
* The affine line is an object over its quotient by the multiplicative group. A point of it is one,
  if it is not zero.
* The maps between two points of a discrete space with a discrete group are the elements of the
  group that take one to the other.
* The topology is the one that the étale topology of schemes induces. So the functions form a sheaf.
* A unit has a root on a covering, if the order of the root is invertible. The sieve of the maps on
  which the coordinate of the affine line has a root is no covering, if the order of the root is the
  characteristic.
* The origin and its complement do not cover the affine line.
* The sheaves do not depend on the presentation of the quotient stack.
-/

namespace WebsterWilliamson.QuotientStack.LisseEtale.Sanity

open AlgebraicGeometry CategoryTheory QuotientStack.Sanity

noncomputable section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

section Objects

theorem formallyEtale : Algebra.FormallyEtale k F := .of_isSeparable k F

open Bicategory Pseudofunctor.CoGrothendieck in
variable (F) in
/-- **The lisse-étale site of an algebraic stack.** An algebraic quotient stack `S` over a field `k`
is the quotient of a scheme `X` by a group scheme `G`. The quotient stack `M` of `X` by `G` is an
algebraic stack over `k`. The objects of the site of `S` over `F` are among the schemes that are
smooth over the base change of `M` to `F`, with the same maps and the same coverings, and every such
scheme has an étale covering by them. -/
theorem exists_isDenseSubsite (hS : S.IsAlgebraic) :
    ∃ (G X : Over (Spec (.of k))) (_ : GrpObj G) (_ : ModObj G X) (_ : S.SchemeAction G X)
      (M : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{0, 1})
      (φ : Pseudofunctor.StrongTrans (actionPrestack.{1} G X) M) (_ : IsQuotientStack φ)
      (_ : (forget M).IsAlgebraicStack)
      (u : LisseEtale S F ⥤ SmoothOver ((forget M).baseProjection (spec k F))),
      u.Full ∧ u.Faithful ∧ u.IsDenseSubsite (lisseEtaleTopology S F) (SmoothOver.topology _) := by
  obtain ⟨G, X, _, _, ⟨_, _⟩, ⟨_, _, _⟩, ⟨P⟩⟩ := (isAlgebraic_iff_exists_schemeAction S).1 hS
  have : IsAffineHom G.hom := inferInstance
  obtain ⟨M, φ, hφ⟩ := exists_isQuotientStack G X
  have := hφ.isFiberedInGroupoids_forget
  exact ⟨G, X, _, _, P, M, φ, hφ, hφ.isAlgebraicStack, P.toSmoothOver F hφ, inferInstance,
    inferInstance, inferInstance⟩

/-- The smoothness of a point with values in an algebra over `F` is the one over the stack over `F`:
in the lifting property one can take the algebras over `F` and the lifts that are linear over `F`. -/
theorem isSmooth_iff_forall_comp_eq {A : Type} [CommRing A] [Algebra k A] (s : F →ₐ[k] A)
    (x : S.Points A) :
    IsSmooth x ↔ ∀ (B : Type) [CommRing B] [Algebra k B] (b : F →ₐ[k] B) (I : Ideal B), I ^ 2 = ⊥ →
      ∀ (y : S.Points B) (f : A →ₐ[k] B ⧸ I) (g : S.Group (B ⧸ I)),
        f.comp s = (Ideal.Quotient.mkₐ k I).comp b →
          g • mapPoint f x = mapPoint (Ideal.Quotient.mkₐ k I) y →
            ∃ (f' : A →ₐ[k] B) (g' : S.Group B), f'.comp s = b ∧
              (Ideal.Quotient.mkₐ k I).comp f' = f ∧ mapGroup (Ideal.Quotient.mkₐ k I) g' = g ∧
                g' • mapPoint f' x = y := by
  have := formallyEtale (k := k) (F := F)
  refine ⟨fun h B _ _ b I hI y f g hb hg ↦ ?_, fun h B _ _ I hI y f g hg ↦ ?_⟩
  · obtain ⟨f', g', hf, hg', hy⟩ := h B I hI y f g hg
    refine ⟨f', g', (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).1 ?_, hf, hg', hy⟩
    change (Ideal.Quotient.mkₐ k I).comp (f'.comp s) = (Ideal.Quotient.mkₐ k I).comp b
    rw [← AlgHom.comp_assoc, hf, hb]
  · obtain ⟨b, hb⟩ := (Algebra.FormallyEtale.comp_bijective (R := k) (A := F) I hI).2 (f.comp s)
    obtain ⟨f', g', -, hf⟩ := h B b I hI y f g hb.symm hg
    exact ⟨f', g', hf⟩

/-- The objects over the point are smooth schemes over `F`. -/
theorem smooth_structureMap (p : LisseEtale (pointStack k) F) :
    p.structureMap.toRingHom.Smooth := by
  let := p.structureMap.toRingHom.toAlgebra
  have : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  have := formallyEtale (k := k) (F := F)
  have : Algebra.FormallySmooth F p.ring :=
    Algebra.FormallySmooth.iff_restrictScalars.1 ((isSmooth_pointStack_iff k _).1 p.isSmooth)
  have : Algebra.FiniteType F p.ring := p.finiteType
  exact ⟨inferInstance, .of_finiteType.1 inferInstance⟩

variable (k) in
/-- A smooth affine scheme over `F` as an object over the point. -/
def pointObject (A : Type) [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A]
    [Algebra.FiniteType F A] [Algebra.FormallySmooth F A] : LisseEtale (pointStack k) F :=
  have := formallyEtale (k := k) (F := F)
  ⟨⟨.of k A, IsScalarTower.toAlgHom k F A, PUnit.unit⟩,
    (RingHom.finiteType_algebraMap.2 inferInstance : (algebraMap F A).FiniteType),
    (isSmooth_pointStack_iff k _).2 (.comp k F A)⟩

/-- Over the base field itself, the objects are the smooth points with values in the algebras of
finite type. -/
theorem exists_equiv : ∃ e : LisseEtale S k ≃ {p : (A : CommAlgCat.{0} k) × S.Points A //
    Algebra.FiniteType k p.1 ∧ IsSmooth p.2}, ∀ p, (e p).1 = ⟨p.ring, p.point⟩ :=
  ⟨{  toFun p := ⟨⟨p.ring, p.point⟩, by
        rw [← RingHom.finiteType_algebraMap, ← p.structureMap.comp_algebraMap]
        exact p.finiteType, p.isSmooth⟩
      invFun p :=
        ⟨⟨p.1.1, Algebra.ofId k p.1.1, p.1.2⟩, RingHom.finiteType_algebraMap.2 p.2.1, p.2.2⟩
      left_inv p :=
        Subtype.ext <| Sigma.ext rfl <| heq_of_eq <| Prod.ext (Subsingleton.elim _ _) rfl
      right_inv _ := rfl }, fun _ ↦ rfl⟩

/-- A closed point of the affine line is no object: the schemes over the origin are empty. -/
theorem subsingleton_ring (p : LisseEtale (affineStack k (Polynomial k)) F)
    (hp : lineValue p.point = 0) : Subsingleton p.ring := by
  let I : Ideal (DualNumber p.ring) := Ideal.span {DualNumber.eps}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  let c : p.ring →ₐ[k] DualNumber p.ring ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp (Algebra.algHom k p.ring (DualNumber p.ring))
  obtain ⟨f, g, -, -, h⟩ := p.isSmooth (DualNumber p.ring) I hI
    (Polynomial.aeval (R := k) (DualNumber.eps : DualNumber p.ring))
    c 1 (by
      refine Polynomial.algHom_ext (f := (_ : Polynomial k →ₐ[k] DualNumber p.ring ⧸ I))
        (((congrArg c hp).trans (map_zero c)).trans ?_)
      refine Eq.symm ((congrArg (Ideal.Quotient.mk I) (Polynomial.aeval_X _)).trans ?_)
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have h' : f (lineValue p.point) = DualNumber.eps :=
    (DFunLike.congr_fun (F := Polynomial k →ₐ[k] DualNumber p.ring) h Polynomial.X).trans
      (Polynomial.aeval_X _)
  rw [hp, map_zero] at h'
  exact subsingleton_of_zero_eq_one congr(TrivSqZeroExt.snd $h')

/-- The spectrum of the base field is an object over the quotient of a point by a group, if the
group is smooth. -/
theorem exists_bijective_structureMap_iff (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) :
    (∃ p : LisseEtale (classifyingStack k G) k, Function.Bijective p.structureMap) ↔
      ∀ (B : Type) [CommRing B] [Algebra k B] (I : Ideal B), I ^ 2 = ⊥ →
        Function.Surjective (G.map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))) := by
  refine ⟨fun ⟨p, hp⟩ B _ _ I hI g ↦ ?_, fun h ↦ ⟨⟨⟨.of k k, AlgHom.id k k, PUnit.unit⟩,
    .of_surjective _ Function.surjective_id, (isSmooth_classifyingStack_iff k G _).2 h⟩,
    Function.bijective_id⟩⟩
  obtain ⟨-, g', -, hg, -⟩ := p.isSmooth B I hI
    (PUnit.unit : (classifyingStack k G).space.obj _)
    ((Algebra.ofId k _).comp (AlgEquiv.ofBijective p.structureMap hp).symm.toAlgHom) g rfl
  exact ⟨g', hg⟩

/-- The spectrum of the base field is an object over the quotient of a point by the multiplicative
group. -/
theorem exists_bijective_structureMap : ∃ p : LisseEtale (classifyingStack k (unitsFunctor k)) k,
    Function.Bijective p.structureMap := by
  refine (exists_bijective_structureMap_iff _).2 fun B _ _ I hI (g : (B ⧸ I)ˣ) ↦ ?_
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g : B ⧸ I)
  exact ⟨(isUnit_of_isUnit_quotient hI (hb ▸ g.isUnit)).unit, Units.ext hb⟩

variable (k) in
/-- The group of the roots of unity of order `n`. -/
def rootsFunctor (n : ℕ) : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of (rootsOfUnity n A)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom n)

open Polynomial in
/-- Only the empty scheme is an object over the quotient of a point by the roots of unity whose
order is the characteristic: this group is not smooth. -/
theorem subsingleton_ring_of_charP (p : ℕ) [Fact p.Prime] [CharP k p]
    (q : LisseEtale (classifyingStack k (rootsFunctor k p)) F) : Subsingleton q.ring := by
  by_contra hq
  have : Nontrivial q.ring := not_subsingleton_iff_nontrivial.1 hq
  have hp := (Fact.out : p.Prime).two_le
  let J : Ideal q.ring[X] := Ideal.span {X ^ (p * 2)}
  let x : q.ring[X] ⧸ J := Ideal.Quotient.mk J X
  let I : Ideal (q.ring[X] ⧸ J) := Ideal.span {x ^ p}
  have hx : x ^ p ≠ 0 := fun h ↦ by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
    simpa using h p (by lia)
  have : Nontrivial (q.ring[X] ⧸ J) := nontrivial_of_ne _ _ hx
  have : CharP (q.ring[X] ⧸ J) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_eq_bot, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h₁ : Ideal.Quotient.mk I (1 + x) ^ p = 1 := by
    rw [← map_pow, add_pow_char, one_pow, map_add, map_one,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), add_zero]
  obtain ⟨-, (g : rootsOfUnity p (q.ring[X] ⧸ J)), -, hg, -⟩ := q.isSmooth _ I hI
    (PUnit.unit : (classifyingStack k (rootsFunctor k p)).space.obj _)
    (IsScalarTower.toAlgHom k q.ring _) (rootsOfUnity.mkOfPowEq _ h₁) rfl
  have hg₁ : (g.1 : q.ring[X] ⧸ J) ^ p = 1 := (mem_rootsOfUnity' p g.1).1 g.2
  have hg₂ : Ideal.Quotient.mk I g.1 = Ideal.Quotient.mk I (1 + x) :=
    congr(($hg : rootsOfUnity p ((q.ring[X] ⧸ J) ⧸ I)).1.1)
  have hg₃ : (g.1 - (1 + x)) ^ p ∈ I ^ 2 := Ideal.pow_le_pow_right hp
    (Ideal.pow_mem_pow ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hg₂) p)
  rw [hI, Ideal.mem_bot, sub_pow_char, hg₁, add_pow_char, one_pow] at hg₃
  exact hx (by simpa using hg₃)

/-- The spectrum of the base field is no object over the quotient of a point by the roots of unity
whose order is the characteristic. -/
theorem not_exists_bijective_structureMap (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ ∃ q : LisseEtale (classifyingStack k (rootsFunctor k p)) k,
      Function.Bijective q.structureMap := fun ⟨q, hq⟩ ↦
  have := subsingleton_ring_of_charP p q
  not_subsingleton k hq.1.subsingleton

variable (k) in
/-- The quotient of the multiplicative group by itself, where an element acts by its `n`-th
power. -/
def powerStack (n : ℕ) : QuotientStack k :=
  mk (unitsFunctor k) (unitsFunctor k ⋙ forget _)
    (fun A ↦ .compHom (A : Type)ˣ (powMonoidHom (α := (A : Type)ˣ) n))
    fun f g x ↦ (map_mul (Units.map f.hom.toMonoidHom) (g ^ n) x).trans
      (congrArg (· * _) (map_pow (Units.map f.hom.toMonoidHom) g n))

/-- A unit as a point of the multiplicative group. -/
def unitPoint {A : Type} [CommRing A] [Algebra k A] (n : ℕ) (x : Aˣ) : (powerStack k n).Points A :=
  x

/-- The automorphisms of the points are the roots of unity. -/
theorem nonempty_aut_unitPoint {A : Type} [CommRing A] [Algebra k A] (n : ℕ) (x : Aˣ) :
    Nonempty (Aut (quotientPoint k (unitPoint (k := k) n x)) ≃* rootsOfUnity n A) := by
  obtain ⟨e⟩ := nonempty_aut_quotientPoint k (unitPoint (k := k) n x)
  have h : MulAction.stabilizer ((powerStack k n).Group A) (unitPoint (k := k) n x) =
      rootsOfUnity n A :=
    Subgroup.ext fun (g : Aˣ) ↦ mul_eq_right (a := g ^ n) (b := x)
  exact ⟨e.trans (MulEquiv.subgroupCongr h)⟩

open LaurentPolynomial in
/-- The multiplicative group is an object over its quotient by the `n`-th powers. -/
theorem exists_unitPoint_T (n : ℕ) : ∃ q : LisseEtale (powerStack k n) F,
    q.1 = ⟨.of k F[T;T⁻¹], IsScalarTower.toAlgHom k F F[T;T⁻¹], unitPoint n (isUnit_T 1).unit⟩ := by
  have := formallyEtale (k := k) (F := F)
  refine ⟨⟨_, (RingHom.finiteType_algebraMap.2 inferInstance :
    (algebraMap F F[T;T⁻¹]).FiniteType), ?_⟩, rfl⟩
  intro B _ _ I hI (y : Bˣ) f (g : (B ⧸ I)ˣ) h
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g : B ⧸ I)
  let g' : Bˣ := (isUnit_of_isUnit_quotient hI (hb ▸ g.isUnit)).unit
  have hg : Units.map (Ideal.Quotient.mk I).toMonoidHom g' = g := Units.ext hb
  obtain ⟨e, he⟩ := Algebra.FormallySmooth.comp_surjective k F I hI
    (f.comp (IsScalarTower.toAlgHom k F F[T;T⁻¹]))
  let f' : F[T;T⁻¹] →ₐ[k] B :=
    { eval₂ e.toRingHom ((g' ^ n)⁻¹ * y) with
      commutes' c := (eval₂_C _ _ _).trans (e.commutes c) }
  have hT : Units.map f'.toMonoidHom (isUnit_T 1).unit = (g' ^ n)⁻¹ * y :=
    Units.ext ((eval₂_T _ _ 1).trans (by rw [zpow_one]))
  refine ⟨f', g', ?_, hg, ?_⟩
  · refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      (.powers (Polynomial.X : Polynomial F)) (Polynomial.ringHom_ext (fun a ↦ ?_) ?_))
    · change Ideal.Quotient.mk I (f' (algebraMap _ _ (Polynomial.C a))) = f (algebraMap _ _ _)
      rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
      exact (congrArg (Ideal.Quotient.mk I) (eval₂_C _ _ a)).trans congr($he a)
    · change Ideal.Quotient.mk I (f' (algebraMap _ _ Polynomial.X)) = f (algebraMap _ _ _)
      rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      have h₁ : g ^ n * Units.map f.toMonoidHom (isUnit_T 1).unit =
        Units.map (Ideal.Quotient.mk I).toMonoidHom y := h
      have h₂ := congrArg (Units.map (Ideal.Quotient.mk I).toMonoidHom) hT
      rw [map_mul, map_inv, map_pow, hg, ← h₁, inv_mul_cancel_left] at h₂
      exact congrArg Units.val h₂
  · change g' ^ n * Units.map f'.toMonoidHom (isUnit_T 1).unit = y
    rw [hT, mul_inv_cancel_left]

/-- A point of the affine line is an object over the quotient by the multiplicative group, if it is
not zero. -/
theorem exists_linePoint_iff (x : F) : (∃ p : LisseEtale (lineStack k) F,
    p.1 = ⟨.of k F, AlgHom.id k F, linePoint k x⟩) ↔ x ≠ 0 := by
  have := formallyEtale (k := k) (F := F)
  rw [← isSmooth_linePoint_iff k]
  exact ⟨fun ⟨p, hp⟩ ↦ by have := p.2.2; rw [hp] at this; exact this,
    fun h ↦ ⟨⟨_, .of_surjective _ Function.surjective_id, h⟩, rfl⟩⟩

open Polynomial in
/-- The affine line is an object over its quotient by the multiplicative group. -/
theorem exists_linePoint_X : ∃ p : LisseEtale (lineStack k) F,
    p.1 = ⟨.of k F[X], IsScalarTower.toAlgHom k F F[X], linePoint k (X : F[X])⟩ :=
  have := formallyEtale (k := k) (F := F)
  ⟨⟨_, (RingHom.finiteType_algebraMap.2 inferInstance : (algebraMap F F[X]).FiniteType),
    isSmooth_linePoint_X k⟩, rfl⟩

/-- The site is essentially small. -/
theorem essentiallySmall : EssentiallySmall.{0} (LisseEtale S F) := inferInstance

variable {G X : Type} [_root_.Group G] [MulAction G X]

variable (k F) in
/-- A point of a discrete space with a discrete group as an object. -/
def discretePoint (x : X) : LisseEtale (discreteStack k G X) F :=
  have := formallyEtale (k := k) (F := F)
  ⟨⟨.of k F, AlgHom.id k F, x⟩, .of_surjective _ Function.surjective_id,
    isSmooth_discreteStack (A := F) x⟩

/-- The maps between two points of a discrete space with a discrete group are the elements of the
group that take one to the other. -/
def homEquiv (x y : X) :
    (discretePoint (G := G) k F x ⟶ discretePoint k F y) ≃ {g : G // g • x = y} where
  toFun f := ⟨f.translation, f.translation_smul⟩
  invFun g := .mk (AlgHom.id k F) rfl g.1 g.2
  left_inv f := Hom.ext f.comp_structureMap.symm rfl
  right_inv _ := rfl

theorem nonempty_hom_equiv (x y : X) :
    Nonempty ((discretePoint (G := G) k F x ⟶ discretePoint k F y) ≃ {g : G // g • x = y}) :=
  ⟨homEquiv x y⟩

end Objects

section Torsors

/-- A torsor for a smooth affine group has a section on an étale covering. Here `H` and `B` are the
functions on the group and on the torsor, and `C` is a flat covering on which the torsor is
trivial. -/
theorem exists_etale_section_of_torsor {A : Type} [CommRing A] [Algebra k A] (H B C : Type)
    [CommRing H] [Algebra k H] [Algebra.Smooth k H] [Nontrivial H] [CommRing B] [Algebra A B]
    [CommRing C] [Algebra k C] [Algebra A C] [Module.FaithfullyFlat A C]
    (e : TensorProduct A C B ≃ₐ[C] TensorProduct k C H) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A'), Algebra.Etale A A' ∧
      Module.FaithfullyFlat A A' ∧ Nonempty (B →ₐ[A] A') := by
  have : Algebra.Smooth C (TensorProduct A C B) := .of_equiv e.symm
  have : Algebra.Smooth A B := .of_smooth_tensorProduct_of_faithfullyFlat C
  have : Module.FaithfullyFlat C (TensorProduct A C B) := .of_linearEquiv C _ e.toLinearEquiv
  refine Checks.SmoothEtale.exists_etale_section fun P ↦ ?_
  obtain ⟨Q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := C) P
  obtain ⟨T, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := C)
    (B := TensorProduct A C B) Q
  refine ⟨T.comap (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := B)).toRingHom, ?_⟩
  simp only [← PrimeSpectrum.comap_comp_apply]
  congr 1
  ext a
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm

variable (S) in
/-- A map from the spectrum of `A` to a quotient stack, as a torsor for the group with an
equivariant map to the space. -/
structure TorsorPoint (A : Type) [CommRing A] [Algebra k A] where
  /-- The functions on the torsor. -/
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra k ring]
  /-- The map to the spectrum of `A`. -/
  base : A →ₐ[k] ring
  /-- The action of the group. -/
  mulAction (D : Type) [CommRing D] [Algebra k D] : MulAction (S.Group D) (ring →ₐ[k] D)
  comp_smul {D E : Type} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E] (f : D →ₐ[k] E)
    (g : S.Group D) (b : ring →ₐ[k] D) : f.comp (g • b) = mapGroup f g • f.comp b
  smul_comp_base {D : Type} [CommRing D] [Algebra k D] (g : S.Group D) (b : ring →ₐ[k] D) :
    (g • b).comp base = b.comp base
  existsUnique_smul {D : Type} [CommRing D] [Algebra k D] (b b' : ring →ₐ[k] D) :
    b.comp base = b'.comp base → ∃! g : S.Group D, g • b = b'
  /-- The map to the space. -/
  point : S.Points ring
  mapPoint_smul {D : Type} [CommRing D] [Algebra k D] (g : S.Group D) (b : ring →ₐ[k] D) :
    mapPoint (g • b) point = g • mapPoint b point

namespace TorsorPoint

attribute [local instance] commRing algebra mulAction

variable {A : Type} [CommRing A] [Algebra k A] (t : TorsorPoint S A)

/-- The map to the quotient stack is smooth: the map from the torsor to the space has the lifting
property for the quotients by ideals with square zero. -/
def IsSmooth : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra k D] (I : Ideal D), I ^ 2 = ⊥ →
    ∀ (y : S.Points D) (b : t.ring →ₐ[k] D ⧸ I),
      mapPoint b t.point = mapPoint (Ideal.Quotient.mkₐ k I) y →
        ∃ b' : t.ring →ₐ[k] D, (Ideal.Quotient.mkₐ k I).comp b' = b ∧ mapPoint b' t.point = y

variable {t} in
/-- A section of the torsor over an étale algebra gives a smooth point. -/
theorem IsSmooth.isSmooth_mapPoint (ht : t.IsSmooth) {A' : Type} [CommRing A'] [Algebra k A']
    (i : A →ₐ[k] A') (hi : i.toRingHom.FormallyEtale) (u : t.ring →ₐ[k] A')
    (hu : u.comp t.base = i) : QuotientStack.IsSmooth (mapPoint u t.point) := by
  intro D _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨b, hb, hb'⟩ := ht D I hI y (g • f.comp u) (by
    rw [t.mapPoint_smul, mapPoint_comp, hg])
  let : Algebra A A' := i.toRingHom.toAlgebra
  let : Algebra A D := (b.comp t.base).toRingHom.toAlgebra
  have : Algebra.FormallyEtale A A' := hi
  have e₁ : q.comp (b.comp t.base) = f.comp i := by
    rw [← AlgHom.comp_assoc, hb, t.smul_comp_base, AlgHom.comp_assoc, hu]
  let fA : A' →ₐ[A] D ⧸ I := ⟨f.toRingHom, fun a ↦ congr($e₁ a).symm⟩
  obtain ⟨f₁, h₁⟩ := (Algebra.FormallyEtale.comp_bijective (R := A) (A := A') I hI).2 fA
  have e₂ (a : A) : f₁ (i a) = b (t.base a) := f₁.commutes a
  let f' : A' →ₐ[k] D := ⟨f₁.toRingHom, fun c ↦ by simp⟩
  have h₂ : q.comp f' = f := AlgHom.ext fun a ↦ congr($h₁ a)
  obtain ⟨g', hg', -⟩ := t.existsUnique_smul (f'.comp u) b (by
    rw [AlgHom.comp_assoc, hu]
    exact AlgHom.ext e₂)
  refine ⟨f', g', h₂, ?_, ?_⟩
  · refine (t.existsUnique_smul (f.comp u) (g • f.comp u) (t.smul_comp_base ..).symm).unique ?_ rfl
    rw [← hb, ← hg', t.comp_smul, ← AlgHom.comp_assoc, h₂]
  · rw [← mapPoint_comp, ← t.mapPoint_smul, hg', hb']

/-- For a smooth affine group, the objects of the site are enough: a smooth map to the quotient
stack, from an affine scheme of finite type over `F`, is an object on an étale covering. -/
theorem exists_object (ht : t.IsSmooth) (s : F →ₐ[k] A) (hs : s.toRingHom.FiniteType) (H C : Type)
    [CommRing H] [Algebra k H] [Algebra.Smooth k H] [Nontrivial H] [CommRing C] [Algebra k C]
    [Algebra A C] [Module.FaithfullyFlat A C]
    (e : letI := t.base.toRingHom.toAlgebra
      TensorProduct A C t.ring ≃ₐ[C] TensorProduct k C H) :
    ∃ (q : LisseEtale S F) (i : A →ₐ[k] q.ring) (u : t.ring →ₐ[k] q.ring),
      i.toRingHom.Etale ∧ i.toRingHom.FaithfullyFlat ∧ i.comp s = q.structureMap ∧
        u.comp t.base = i ∧ mapPoint u t.point = q.point := by
  let : Algebra A t.ring := t.base.toRingHom.toAlgebra
  obtain ⟨A', _, _, h₁, h₂, ⟨u⟩⟩ := exists_etale_section_of_torsor (k := k) H t.ring C e
  let : Algebra k A' := Algebra.compHom A' (algebraMap k A)
  have : IsScalarTower k A A' := .of_algebraMap_eq fun _ ↦ rfl
  let i : A →ₐ[k] A' := IsScalarTower.toAlgHom k A A'
  have e₂ (a : A) : u (t.base a) = i a := u.commutes a
  let u' : t.ring →ₐ[k] A' := ⟨u.toRingHom, fun c ↦ by simp⟩
  have h₃ : i.toRingHom.FiniteType :=
    (RingHom.finiteType_algebraMap (A := A) (B := A')).2 inferInstance
  have h₄ : i.toRingHom.FormallyEtale :=
    (RingHom.formallyEtale_algebraMap (R := A) (S := A')).2 inferInstance
  have h₅ : i.toRingHom.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2 h₂
  exact ⟨⟨⟨.of k A', i.comp s, mapPoint u' t.point⟩, h₃.comp hs,
    ht.isSmooth_mapPoint i h₄ u' (AlgHom.ext e₂)⟩, i, u',
    (RingHom.etale_algebraMap (R := A) (S := A')).2 h₁, h₅, rfl, AlgHom.ext e₂, rfl⟩

end TorsorPoint

end Torsors

section Coverings

variable (S F) in
/-- The topology is induced by the étale topology of schemes: it is the finest topology for which
the étale sheaves on schemes restrict to sheaves. -/
theorem lisseEtaleTopology_eq_inducedTopology :
    lisseEtaleTopology S F = (scheme S F).inducedTopology Scheme.etaleTopology :=
  le_antisymm (Functor.le_inducedTopology_iff.2 inferInstance) fun _ R hR ↦
    (mem_lisseEtaleTopology_iff R).2
      ((CoverPreserving.of_isContinuous (scheme S F) _ _).cover_preserve hR)

variable (S F) in
/-- The functions form a sheaf. -/
theorem isSheaf_functionPresheaf :
    Presheaf.IsSheaf (lisseEtaleTopology S F) (functionPresheaf S F) :=
  (functionSheaf S F).2

/-- The empty sieve covers the empty scheme only. -/
theorem bot_mem_lisseEtaleTopology_iff (p : LisseEtale S F) :
    ⊥ ∈ lisseEtaleTopology S F p ↔ Subsingleton p.ring := by
  rw [← PrimeSpectrum.isEmpty_iff_subsingleton]
  exact ⟨fun h ↦ ⟨fun P ↦ by obtain ⟨_, _, h, _⟩ := h P; exact h⟩, fun h P ↦ h.elim P⟩

open Polynomial in
/-- A unit has a root in an étale algebra, if the order of the root is invertible. -/
theorem exists_etale_pow_eq {A : Type} [CommRing A] (a : Aˣ) {n : ℕ} (hn : IsUnit (n : A))
    (P : PrimeSpectrum A) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B), Algebra.Etale A B ∧
      (∃ b : B, b ^ n = algebraMap A B a) ∧
        P ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
  have : Nontrivial A := P.nontrivial
  have hn₀ : n ≠ 0 := by
    rintro rfl
    simp at hn
  let E : StandardEtalePair A :=
    { f := X ^ n - C (a : A)
      monic_f := monic_X_pow_sub_C _ hn₀
      g := X
      cond := by
        obtain ⟨m, hm⟩ := hn.exists_left_inv
        refine ⟨C m, 0, n - 1, ?_⟩
        rw [mul_zero, add_zero, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
          mul_right_comm, ← C_mul, mul_comm (n : A), hm, C_1, one_mul] }
  refine ⟨E.Ring, inferInstance, inferInstance, inferInstance, ⟨E.X, ?_⟩, ?_⟩
  · simpa [E, sub_eq_zero] using E.hasMap_X.1
  · let K := AlgebraicClosure P.asIdeal.ResidueField
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A K a) (Nat.pos_of_ne_zero hn₀)
    have h : E.HasMap b := by
      refine ⟨by simp [E, hb], ?_⟩
      have h₁ : IsUnit (b ^ n) := hb ▸ a.isUnit.map (algebraMap A K)
      simpa [E] using (isUnit_pow_iff hn₀).1 h₁
    refine ⟨PrimeSpectrum.comap (E.lift b h).toRingHom ⊥, ?_⟩
    have h₂ : (E.lift b h).toRingHom.comp (algebraMap A E.Ring) = algebraMap A K :=
      (E.lift b h).comp_algebraMap
    rw [← PrimeSpectrum.comap_comp_apply, h₂]
    refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
    change algebraMap A K x = 0 ↔ _
    rw [IsScalarTower.algebraMap_apply A P.asIdeal.ResidueField K, map_eq_zero,
      Ideal.algebraMap_residueField_eq_zero]

/-- A unit has a root on a covering, if the order of the root is invertible. -/
theorem mem_lisseEtaleTopology_of_pow (p : LisseEtale S F) (a : p.ringˣ) {n : ℕ}
    (hn : IsUnit (n : p.ring)) (R : Sieve p)
    (hR : ∀ ⦃q⦄ (f : q ⟶ p), (∃ b, b ^ n = f.algHom a) → R f) : R ∈ lisseEtaleTopology S F p := by
  intro P
  obtain ⟨B, _, _, hB, hb, hP⟩ := exists_etale_pow_eq a hn P
  let : Algebra k B := Algebra.compHom B (algebraMap k p.ring)
  have : IsScalarTower k p.ring B := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨_, p.ofEtaleMap B, hR _ hb, p.isEtale_ofEtaleMap B, hP⟩

variable (k F) in
/-- The affine line over the point. -/
def line : LisseEtale (pointStack k) F := pointObject k (Polynomial F)

variable (k F) in
/-- The coordinate of the affine line. -/
def coordinate : (line k F).ring := (Polynomial.X : Polynomial F)

/-- The endomorphisms of the affine line are the polynomials: a map need not be étale. -/
theorem existsUnique_endomorphism_line (a : Polynomial F) :
    ∃! f : line k F ⟶ line k F, f.algHom (coordinate k F) = a := by
  let e : Polynomial F →ₐ[F] Polynomial F := Polynomial.aeval a
  refine ⟨.mk (p := line k F) (q := line k F) (e.restrictScalars k)
    (AlgHom.ext fun c ↦ e.commutes c) 1 rfl, Polynomial.aeval_X a, fun f hf ↦ Hom.ext ?_ rfl⟩
  let f' : Polynomial F →ₐ[F] Polynomial F :=
    { f.algHom.toRingHom with commutes' := DFunLike.congr_fun f.comp_structureMap }
  have h : f' = e := Polynomial.algHom_ext (hf.trans (Polynomial.aeval_X a).symm)
  exact AlgHom.ext fun x ↦ congr($h x)

/-- The origin and its complement do not cover the affine line: the origin is not open. -/
theorem not_mem_lisseEtaleTopology (R : Sieve (line k F)) (hR : ∀ ⦃q⦄ (f : q ⟶ line k F), R f →
    f.algHom (coordinate k F) = 0 ∨ IsUnit (f.algHom (coordinate k F))) :
    R ∉ lisseEtaleTopology _ F (line k F) := by
  intro h
  let P : PrimeSpectrum (Polynomial F) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X⟩
  obtain ⟨q, f, hf, hf', Q, hQ⟩ := h P
  have hX : f.algHom (coordinate k F) ∈ Q.asIdeal := by
    change coordinate k F ∈ (Q.comap f.algHom.toRingHom).asIdeal
    rw [hQ]
    exact Ideal.mem_span_singleton_self _
  obtain h₀ | h₀ := hR f hf
  · let : Algebra (Polynomial F) q.ring := f.algHom.toRingHom.toAlgebra
    have : Algebra.Etale (Polynomial F) q.ring := hf'
    have h₁ : IsSMulRegular (Polynomial F) (Polynomial.X : Polynomial F) :=
      IsLeftRegular.isSMulRegular (IsRegular.of_ne_zero Polynomial.X_ne_zero).left
    have h₂ : IsSMulRegular q.ring (algebraMap (Polynomial F) q.ring Polynomial.X) := h₁.of_flat
    refine Q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [h₂ (a₁ := 1) (a₂ := 0) ?_]
    · exact zero_mem _
    · change f.algHom (coordinate k F) * 1 = f.algHom (coordinate k F) * 0
      rw [h₀, zero_mul, zero_mul]
  · exact Q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hX h₀)

open Polynomial TensorProduct KaehlerDifferential in
/-- The coordinate of the affine line has no root in an étale algebra, if the order of the root is
the characteristic. -/
theorem subsingleton_of_pow_eq {p : ℕ} (hp : (p : F) = 0) {B : Type*} [CommRing B] [Algebra F[X] B]
    [Algebra.Etale F[X] B] {b : B} (hb : b ^ p = algebraMap F[X] B X) : Subsingleton B := by
  let : Algebra F B := Algebra.compHom B (algebraMap F F[X])
  have : IsScalarTower F F[X] B := .of_algebraMap_eq fun _ ↦ rfl
  have hp' : (p : B) = 0 := by rw [← map_natCast (algebraMap F B), hp, map_zero]
  have h₁ : D F B (algebraMap F[X] B X) = 0 := by
    rw [← hb, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul B, hp', zero_smul]
  have h₂ : (1 : B) ⊗ₜ[F[X]] D F F[X] X = 0 := by
    rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, h₁, map_zero]
  have h₃ := congrArg (TensorProduct.rid F[X] B ∘ (polynomialEquiv F).toLinearMap.lTensor B) h₂
  have h₄ : (1 : B) = 0 := by simpa [polynomialEquiv_D] using h₃
  exact subsingleton_of_zero_eq_one h₄.symm

/-- The sieve of the maps on which the coordinate of the affine line has a root is no covering, if
the order of the root is the characteristic. -/
theorem not_mem_lisseEtaleTopology_of_pow {p : ℕ} (hp : (p : F) = 0) (R : Sieve (line k F))
    (hR : ∀ ⦃q⦄ (f : q ⟶ line k F), R f → ∃ b, b ^ p = f.algHom (coordinate k F)) :
    R ∉ lisseEtaleTopology _ F (line k F) := by
  intro h
  obtain ⟨q, f, hf, hf', Q, hQ⟩ := h (⊥ : PrimeSpectrum (Polynomial F))
  obtain ⟨b, hb⟩ := hR f hf
  let : Algebra (Polynomial F) q.ring := f.algHom.toRingHom.toAlgebra
  have : Algebra.Etale (Polynomial F) q.ring := hf'
  have := subsingleton_of_pow_eq hp hb
  exact Q.2.ne_top (Subsingleton.elim _ _)

end Coverings

section Presentations

variable {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsEquivalence)
include hφ

variable (F) in
/-- The schemes over a quotient stack as schemes over another presentation of it. -/
def present : LisseEtale S F ⥤ LisseEtale T F where
  obj p := ⟨⟨p.ring, p.structureMap, φ.onPoints p.point⟩, p.finiteType, hφ.isSmooth p.isSmooth⟩
  map f := .mk f.algHom f.comp_structureMap (φ.onGroup _ f.translation)
    ((φ.onPoints_smul _ _).symm.trans ((congrArg φ.onPoints f.translation_smul).trans
      (φ.onPoints_mapPoint _ _)))
  map_id p := Hom.ext rfl (map_one (φ.onGroup p.ring))
  map_comp f g := Hom.ext rfl ((map_mul (φ.onGroup _) _ _).trans
    (congrArg (· * φ.onGroup _ f.translation) (φ.onGroup_mapGroup f.algHom g.translation)))

theorem isEquivalence_present : (present F hφ).IsEquivalence where
  faithful := ⟨fun {p q f g} h ↦ by
    have e : f.algHom = g.algHom := congr(($h).algHom)
    refine Hom.ext e (((hφ p.ring).1 p.point _ _ ?_).unique ⟨f.translation_smul, rfl⟩
      ⟨g.translation_smul.trans (by rw [e]), congr(($h).translation).symm⟩)
    rw [← φ.onPoints_smul, f.translation_smul]⟩
  full := ⟨fun {p q} f ↦ by
    obtain ⟨g, ⟨h₁, h₂⟩, -⟩ := (hφ p.ring).1 p.point (mapPoint f.algHom q.point) f.translation
      (f.translation_smul.trans (φ.onPoints_mapPoint ..).symm)
    exact ⟨.mk f.algHom f.comp_structureMap g h₁, Hom.ext rfl h₂⟩⟩
  essSurj := ⟨fun q ↦ by
    obtain ⟨x, h, hx⟩ := (hφ q.ring).2 q.point
    let p : LisseEtale S F := ⟨⟨q.ring, q.structureMap, x⟩, q.finiteType,
      (hφ.isUniversal hx).isSmooth q.isSmooth⟩
    have h₁ : h⁻¹ • q.point = φ.onPoints x := inv_smul_eq_iff.2 hx.symm
    let i : (present F hφ).obj p ⟶ q :=
      .mk (p := (present F hφ).obj p) (AlgHom.id k q.ring) rfl h (hx.trans (mapPoint_id _).symm)
    let j : q ⟶ (present F hφ).obj p :=
      .mk (q := (present F hφ).obj p) (AlgHom.id k q.ring) rfl h⁻¹ (h₁.trans (mapPoint_id _).symm)
    exact ⟨p, ⟨⟨i, j, Hom.ext rfl ((congrArg (· * h) (mapGroup_id h⁻¹)).trans (inv_mul_cancel h)),
      Hom.ext rfl ((congrArg (· * h⁻¹) (mapGroup_id h)).trans (mul_inv_cancel h))⟩⟩⟩⟩

/-- The sheaves do not depend on the presentation of the quotient stack. -/
theorem nonempty_sheaf_equivalence (C : Type*) [Category* C] :
    Nonempty (Sheaf (lisseEtaleTopology S F) C ≌ Sheaf (lisseEtaleTopology T F) C) := by
  let f : LisseEtale S F ⥤ LisseEtale T F := present F hφ
  have : f.IsEquivalence := isEquivalence_present hφ
  have : f.asEquivalence.symm.inverse.IsDenseSubsite (lisseEtaleTopology S F)
      (lisseEtaleTopology T F) :=
    { functorPushforward_mem_iff {p R} := by
        rw [mem_lisseEtaleTopology_iff, mem_lisseEtaleTopology_iff, ← Sieve.functorPushforward_comp]
        rfl }
  exact ⟨(f.asEquivalence.symm.sheafCongr (lisseEtaleTopology T F) (lisseEtaleTopology S F) C).symm⟩

omit hφ in
variable (F) in
/-- The sheaves on the quotient of `G × Y` by `G × H` are those on the quotient of `Y` by `H`. -/
theorem nonempty_sheaf_freeProduct (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (S : QuotientStack k)
    (C : Type*) [Category* C] : Nonempty (Sheaf (lisseEtaleTopology (freeProduct G S) F) C ≌
      Sheaf (lisseEtaleTopology S F) C) :=
  nonempty_sheaf_equivalence (isEquivalence_freeProjection G S) C

end Presentations

end

end WebsterWilliamson.QuotientStack.LisseEtale.Sanity
