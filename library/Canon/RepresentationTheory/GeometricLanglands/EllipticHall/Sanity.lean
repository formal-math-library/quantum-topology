import Canon.RepresentationTheory.GeometricLanglands.EllipticHall
import Canon.Lemmas.ComplementaryLemmas.FiniteGroupSheaves
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

namespace EllipticHallSanity

noncomputable section

universe u v w

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry ComplementaryLemmas WithConv

attribute [local instance] endofunctorMonoidalCategory

section Lines

variable (k : Type u) [CommRing k]

/-- The family of lines: over `R` one object, the free module of rank one, with `End = R`. -/
def lines : CommAlgCat.{u} k ⥤ Cat.{u, 0} where
  obj R := Cat.of (SingleObj R)
  map f := (SingleObj.mapHom _ _ f.hom.toRingHom.toMonoidHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Lines

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The trivial action of the loop group on lines. -/
abbrev trivialOnLines (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    GroupPrestack.StrongAction (loopGroupPresheaf k H) (lines k) :=
  GroupPrestack.CategoryAction.trivial _ (lines k)

/-- The number by which `g ∈ G(R_red[[t]])` acts on a spherical line. -/
def scalar (X : CategoryAction.SphericalCategory (trivialOnLines k H)) (R : CommAlgCat.{u} k)
    (g : ArcGroup k H (R ⧸ nilradical R)) : R :=
  (X.iso R g).hom

theorem scalar_one (X : CategoryAction.SphericalCategory (trivialOnLines k H))
    (R : CommAlgCat.{u} k) : scalar X R 1 = 1 := by
  have h : scalar X R 1 * ((1 : R) * 1) = 1 := X.iso_one R
  rwa [mul_one, mul_one] at h

theorem scalar_map (X : CategoryAction.SphericalCategory (trivialOnLines k H))
    {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : ArcGroup k H (R ⧸ nilradical R)) :
    scalar X R' ((arcGroupFunctor k H).map ((CommAlgCat.nilradicalReduction k).map f) g) =
      f.hom (scalar X R g) := by
  have h : (1 : R') * f.hom (scalar X R g) = scalar X R' ((arcGroupFunctor k H).map
      ((CommAlgCat.nilradicalReduction k).map f) g) * 1 * (1 * (1 * 1)) := X.iso_baseChange f g
  simpa using h.symm

section Gm

/-- The Laurent polynomials `k[T, T⁻¹]`, the functions on `𝔾_m`. -/
abbrev GmAlg (k : Type u) [CommRing k] : Type u := AddMonoidAlgebra k ℤ

/-- The constant loop `z ∈ 𝔾_m(R) ⊆ 𝔾_m(R[[t]])`. -/
def constantLoop (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R] (z : Rˣ) :
    ArcGroup k (GmAlg k) R :=
  HopfAlgebra.Points.ofAlgHom k _ (AddMonoidAlgebra.lift k (PowerSeries R) ℤ
    ((Units.coeHom _).comp (zpowersHom _ (Units.map PowerSeries.C.toMonoidHom z))))

theorem constantLoop_map {k : Type u} [CommRing k] {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (z : Rˣ) : (arcGroupFunctor k (GmAlg k)).map f (constantLoop k z) =
      constantLoop k (Units.map f.hom.toRingHom.toMonoidHom z) := by
  refine (pointsMap_comp k (GmAlg k) (PowerSeries.mapAlgHom f.hom) _ _).symm.trans ?_
  refine congrArg (HopfAlgebra.Points.ofAlgHom k _)
    ((AddMonoidAlgebra.lift k (PowerSeries R') ℤ).symm.injective (MonoidHom.ext_mint ?_))
  simp only [AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply, AddMonoidAlgebra.lift_single,
    one_smul, toAdd_ofAdd, MonoidHom.comp_apply, zpowersHom_apply, zpow_one, Units.coeHom_apply,
    Units.coe_map]
  exact PowerSeries.map_C _ _

theorem constantLoop_one (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    constantLoop k (1 : Rˣ) = 1 := by
  refine Units.ext (WithConv.ofConv_injective
    ((AddMonoidAlgebra.lift k (PowerSeries R) ℤ).symm.injective (MonoidHom.ext_mint ?_)))
  change AddMonoidAlgebra.lift k (PowerSeries R) ℤ _ (AddMonoidAlgebra.single 1 1) =
    (1 : WithConv (GmAlg k →ₐ[k] PowerSeries R)) (AddMonoidAlgebra.single 1 1)
  rw [AddMonoidAlgebra.lift_single, AlgHom.convOne_apply, AddMonoidAlgebra.counit_single]
  simp

/-- Rescaling the coordinate infinitesimally, `T ↦ (1 + ε) T`. -/
def rescale (k : Type u) [CommRing k] : GmAlg k →ₐ[k] DualNumber (GmAlg k) :=
  AddMonoidAlgebra.lift k (DualNumber (GmAlg k)) ℤ
    { toFun n := (AddMonoidAlgebra.single n.toAdd 1, AddMonoidAlgebra.single n.toAdd (n.toAdd : k))
      map_one' := by
        refine Prod.ext rfl ?_
        change AddMonoidAlgebra.single 0 (((0 : ℤ) : ℤ) : k) = 0
        rw [Int.cast_zero, AddMonoidAlgebra.single_zero]
      map_mul' a b := by
        refine Prod.ext ?_ ?_
        · change AddMonoidAlgebra.single (a.toAdd + b.toAdd) (1 : k) =
            AddMonoidAlgebra.single a.toAdd 1 * AddMonoidAlgebra.single b.toAdd 1
          rw [AddMonoidAlgebra.single_mul_single, one_mul]
        · change AddMonoidAlgebra.single (a.toAdd + b.toAdd) (((a.toAdd + b.toAdd : ℤ)) : k) =
            AddMonoidAlgebra.single a.toAdd 1 * AddMonoidAlgebra.single b.toAdd (b.toAdd : k) +
            AddMonoidAlgebra.single a.toAdd (a.toAdd : k) * AddMonoidAlgebra.single b.toAdd 1
          rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
            mul_one, ← AddMonoidAlgebra.single_add, Int.cast_add, add_comm (b.toAdd : k)] }

theorem rescale_single (n : ℤ) (c : k) : rescale k (AddMonoidAlgebra.single n c) =
    (AddMonoidAlgebra.single n c, AddMonoidAlgebra.single n (n * c)) := by
  rw [rescale, AddMonoidAlgebra.lift_single]
  refine Prod.ext ?_ ?_
  · change c • AddMonoidAlgebra.single n (1 : k) = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · change c • AddMonoidAlgebra.single n (n : k) = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

theorem fst_rescale (p : GmAlg k) : (rescale k p).fst = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, TrivSqZeroExt.fst_zero]
  | add p q hp hq => rw [map_add, TrivSqZeroExt.fst_add, hp, hq]
  | single n c => rw [rescale_single]; rfl

theorem coeff_snd_rescale (p : GmAlg k) (n : ℤ) :
    (rescale k p).snd.coeff n = n * p.coeff n := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, TrivSqZeroExt.snd_zero]; simp
  | add p q hp hq => rw [map_add, TrivSqZeroExt.snd_add]; simp [hp, hq, mul_add]
  | single m c =>
    rw [rescale_single]
    change (Finsupp.single m (m * c)) n = n * (Finsupp.single m c) n
    by_cases h : m = n
    · subst h; simp
    · simp [h]

/-- The number by which the constant loop `z ∈ Rˣ` acts on a spherical line. -/
def constantScalar (X : CategoryAction.SphericalCategory (trivialOnLines k (GmAlg k)))
    (R : CommAlgCat.{u} k) (z : Rˣ) : R :=
  scalar X R (constantLoop k (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom z))

theorem constantScalar_map (X : CategoryAction.SphericalCategory (trivialOnLines k (GmAlg k)))
    {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (z : Rˣ) :
    constantScalar X R' (Units.map f.hom.toRingHom.toMonoidHom z) =
      f.hom (constantScalar X R z) := by
  have e : Units.map (Ideal.Quotient.mk (nilradical R')).toMonoidHom
      (Units.map f.hom.toRingHom.toMonoidHom z) =
        Units.map ((CommAlgCat.nilradicalReduction k).map f).hom.toRingHom.toMonoidHom
          (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom z) := Units.ext rfl
  have h := constantLoop_map ((CommAlgCat.nilradicalReduction k).map f)
    (Units.map (Ideal.Quotient.mk (nilradical R)).toMonoidHom z)
  rw [← e] at h
  exact (congrArg (scalar X R') h.symm).trans (scalar_map X f _)

/-- Two maps that agree modulo nilpotents do the same to the number of a constant loop. -/
theorem constantScalar_congr (X : CategoryAction.SphericalCategory (trivialOnLines k (GmAlg k)))
    {R R' : CommAlgCat.{u} k} (f g : R ⟶ R') (h : ∀ x, IsNilpotent (f.hom x - g.hom x)) (z : Rˣ) :
    f.hom (constantScalar X R z) = g.hom (constantScalar X R z) := by
  have e : (CommAlgCat.nilradicalReduction k).map f = (CommAlgCat.nilradicalReduction k).map g := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq.2 (h x)
  rw [constantScalar, ← scalar_map, ← scalar_map, e]

/-- The coordinate `T`, a unit of `k[T, T⁻¹]`. -/
def coordinate (k : Type u) [CommRing k] : (GmAlg k)ˣ where
  val := AddMonoidAlgebra.single 1 1
  inv := AddMonoidAlgebra.single (-1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl

/-- The value `T ↦ z`. -/
def valueAt (z : kˣ) : GmAlg k →ₐ[k] k :=
  AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ z))

theorem coordinate_valueAt (z : kˣ) :
    Units.map (valueAt z).toRingHom.toMonoidHom (coordinate k) = z := by
  ext
  change valueAt z (AddMonoidAlgebra.single 1 1) = z
  rw [valueAt, AddMonoidAlgebra.lift_single, one_smul]
  simp

end Gm

/-- The constant loops act trivially on every spherical line of the trivial action, since the
multiplicative group is connected. In particular no object of the spherical category lets a complex
number `z` act on a line by its conjugate. -/
theorem constantScalar_eq_one {k : Type u} [Field k] [CharZero k]
    (X : CategoryAction.SphericalCategory (trivialOnLines k (GmAlg k))) (z : kˣ) :
    constantScalar X (.of k k) z = 1 := by
  let c : GmAlg k := constantScalar X (.of k (GmAlg k)) (coordinate k)
  have h₀ : ∀ n : ℤ, n ≠ 0 → c.coeff n = 0 := fun n hn => by
    have h := constantScalar_congr X (R := .of k (GmAlg k)) (R' := .of k (DualNumber (GmAlg k)))
      (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k _ _)) (CommAlgCat.ofHom (rescale k))
      (fun x => ?_) (coordinate k)
    · have h' := congrArg (fun y : DualNumber (GmAlg k) => y.snd.coeff n) h
      change (0 : GmAlg k).coeff n = (rescale k c).snd.coeff n at h'
      rw [coeff_snd_rescale] at h'
      exact (mul_eq_zero.1 h'.symm).resolve_left (Int.cast_ne_zero.2 hn)
    · refine ⟨2, (pow_two _).trans ?_⟩
      have hy : (TrivSqZeroExt.inl x - rescale k x : DualNumber (GmAlg k)) =
          .inr (TrivSqZeroExt.inl x - rescale k x : DualNumber (GmAlg k)).snd :=
        TrivSqZeroExt.ext (by simp [fst_rescale]) (by simp)
      change (TrivSqZeroExt.inl x - rescale k x : DualNumber (GmAlg k)) *
        (TrivSqZeroExt.inl x - rescale k x) = 0
      rw [hy, TrivSqZeroExt.inr_mul_inr]
  have h₁ : ∀ z : kˣ, constantScalar X (.of k k) z = c.coeff 0 := fun z => by
    have h := constantScalar_map X (R := .of k (GmAlg k)) (R' := .of k k)
      (CommAlgCat.ofHom (valueAt z)) (coordinate k)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (constantScalar X (.of k k)) (coordinate_valueAt z).symm
    · change valueAt z c = _
      have hc : c = AddMonoidAlgebra.single 0 (c.coeff 0) := AddMonoidAlgebra.ext <| by
        ext n
        by_cases hn : n = 0
        · subst hn; simp
        · simp [h₀ n hn, hn]
      rw [hc, valueAt, AddMonoidAlgebra.lift_single]
      simp
  refine (h₁ z).trans ((h₁ 1).symm.trans ?_)
  rw [constantScalar, map_one, constantLoop_one]
  exact scalar_one X _

section Translation

variable (Γ P : Type u) [Group Γ] [MulAction Γ P]

/-- A group acting on a set from the right, `x · g = g⁻¹ x`. -/
def translate : Discrete Γ ⥤ (Discrete P ⥤ Discrete P) :=
  Discrete.functor fun g => Discrete.functor fun x => ⟨g⁻¹ • x⟩

/-- Translation is monoidal. -/
def translateCore : (translate Γ P).CoreMonoidal where
  εIso := Discrete.natIso fun x => Discrete.eqToIso (by
    change x.as = (1 : Γ)⁻¹ • x.as
    rw [inv_one, one_smul])
  μIso g h := Discrete.natIso fun x => Discrete.eqToIso (by
    change h.as⁻¹ • g.as⁻¹ • x.as = (g.as * h.as)⁻¹ • x.as
    rw [mul_inv_rev, mul_smul])
  μIso_hom_natural_left _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  μIso_hom_natural_right _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  associativity _ _ _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  left_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)
  right_unitality _ := NatTrans.ext (funext fun _ => Subsingleton.elim _ _)

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (P : CommAlgCat.{u} k ⥤ Type u) [∀ R, MulAction (G.obj R) (P.obj R)]
  (hP : ∀ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : G.obj R) (x : P.obj R),
    P.map f (g • x) = G.map f g • P.map f x)

include hP in
/-- A group functor acting on a functor of sets, as an action on the discrete categories. -/
def discreteAction : GroupPrestack.CategoryAction G (P ⋙ typeToCat) where
  act R := translate (G.obj R) (P.obj R)
  monoidal R := (translateCore (G.obj R) (P.obj R)).toMonoidal
  baseChange {R R'} f g := Discrete.natIso fun (x : Discrete (P.obj R)) => Discrete.eqToIso (by
    change P.map f ((g : G.obj R)⁻¹ • x.as) = ((G.map f g : G.obj R'))⁻¹ • P.map f x.as
    rw [hP, map_inv])
  baseChange_id _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_comp _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_ε _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  baseChange_μ _ _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

variable {G P}

/-- The underlying element of an invariant object is fixed by the group over every algebra. -/
theorem smul_obj (X : InvariantObject (discreteAction G P hP)) (R : CommAlgCat.{u} k)
    (g : G.obj R) : g • P.map (CommAlgCat.ofHom (Algebra.ofId k R)) X.obj.as =
      P.map (CommAlgCat.ofHom (Algebra.ofId k R)) X.obj.as :=
  (inv_smul_eq_iff.1 (Discrete.eq_of_hom (X.iso R g).hom)).symm

/-- An element carries the structure of an invariant object exactly when the group fixes its images
over all algebras. -/
theorem exists_invariant_iff {K : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : K ⟶ G)
    (x : P.obj (.of k k)) :
    (∃ X : InvariantObject (GroupPrestack.CategoryAction.restrict φ
        (discreteAction G P hP)), X.obj = ⟨x⟩) ↔
      ∀ (R : CommAlgCat.{u} k) (g : K.obj R),
        φ.app R g • P.map (CommAlgCat.ofHom (Algebra.ofId k R)) x =
          P.map (CommAlgCat.ofHom (Algebra.ofId k R)) x := by
  constructor
  · rintro ⟨X, hX⟩ R g
    have h : (φ.app R g)⁻¹ • P.map (CommAlgCat.ofHom (Algebra.ofId k R)) X.obj.as =
      P.map (CommAlgCat.ofHom (Algebra.ofId k R)) X.obj.as := Discrete.eq_of_hom (X.iso R g).hom
    rw [hX] at h
    exact (inv_smul_eq_iff.1 h).symm
  · intro h
    exact ⟨{  obj := ⟨x⟩
              iso R g := Discrete.eqToIso (inv_smul_eq_iff.2 (h R g).symm)
              iso_one _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
              iso_mul _ _ _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
              iso_baseChange _ _ :=
                @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _ }, rfl⟩

end Translation

section Grassmannian

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The points of the affine Grassmannian over reduced algebras, `R ↦ Gr(R_red)`. -/
abbrev grPoints : CommAlgCat.{u} k ⥤ Type u :=
  CommAlgCat.nilradicalReduction k ⋙ loopCosetFunctor k H

instance (R : CommAlgCat.{u} k) : MulAction
    ((CommAlgCat.nilradicalReduction k ⋙ loopGroupPresheaf k H).obj R) ((grPoints k H).obj R) :=
  inferInstanceAs (MulAction (LoopGroup k H (R ⧸ nilradical R))
    (AffineGrassmannian k H (R ⧸ nilradical R)))

theorem grPoints_map_smul {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (g : (CommAlgCat.nilradicalReduction k ⋙ loopGroupPresheaf k H).obj R)
    (x : (grPoints k H).obj R) : (grPoints k H).map f (g • x) =
      (CommAlgCat.nilradicalReduction k ⋙ loopGroupPresheaf k H).map f g •
        (grPoints k H).map f x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective (s := (ArcGroup.toLoopGroup k H _).range) x
  exact congrArg (QuotientGroup.mk (s := (ArcGroup.toLoopGroup k H _).range))
    (map_mul ((loopGroupPresheaf k H).map ((CommAlgCat.nilradicalReduction k).map f)).hom g y)

/-- The loop group acting on the points of the affine Grassmannian, as a strong action. -/
def grAction : GroupPrestack.StrongAction (loopGroupPresheaf k H) (grPoints k H ⋙ typeToCat) :=
  discreteAction _ _ (grPoints_map_smul k H)

/-- The base point of the affine Grassmannian, the class of the arc group. -/
def basepoint : (grPoints k H).obj (.of k k) :=
  (QuotientGroup.mk 1 : AffineGrassmannian k H (k ⧸ nilradical k))

theorem map_basepoint (R : CommAlgCat.{u} k) :
    (grPoints k H).map (CommAlgCat.ofHom (Algebra.ofId k R)) (basepoint k H) =
      (QuotientGroup.mk 1 : AffineGrassmannian k H (R ⧸ nilradical R)) :=
  congrArg (QuotientGroup.mk (s := (ArcGroup.toLoopGroup k H _).range))
    (map_one ((loopGroupPresheaf k H).map ((CommAlgCat.nilradicalReduction k).map _)).hom)

theorem smul_one_eq_iff {R : Type u} [CommRing R] [Algebra k R] (g : LoopGroup k H R) :
    g • (QuotientGroup.mk 1 : AffineGrassmannian k H R) = QuotientGroup.mk 1 ↔
      g ∈ (ArcGroup.toLoopGroup k H R).range := by
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, mul_one, inv_mem_iff, smul_eq_mul, mul_one]

/-- The base point of the affine Grassmannian is spherical: the arc group fixes it. -/
theorem basepoint_spherical :
    ∃ X : CategoryAction.SphericalCategory (grAction k H), X.obj = ⟨basepoint k H⟩ := by
  refine (exists_invariant_iff (grPoints_map_smul k H) _ _).2 fun R g => ?_
  rw [map_basepoint]
  exact (smul_one_eq_iff k H _).2 ⟨g, rfl⟩

/-- The uniformizer `t ∈ 𝔾_m(R((t)))`. -/
def uniformizer (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] :
    LoopGroup k (GmAlg k) R :=
  HopfAlgebra.Points.ofAlgHom k _ (AddMonoidAlgebra.lift k (LaurentSeries R) ℤ
    { toFun n := HahnSeries.single n.toAdd 1
      map_one' := by simp only [toAdd_one, HahnSeries.single_zero_one]
      map_mul' a b := by simp only [toAdd_mul, HahnSeries.single_mul_single, mul_one] })

/-- The uniformizer is not in the arc group: `t⁻¹` has a pole. -/
theorem uniformizer_not_mem (k R : Type u) [CommRing k] [CommRing R] [Algebra k R] [Nontrivial R] :
    uniformizer k R ∉ (ArcGroup.toLoopGroup k (GmAlg k) R).range := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun u : LoopGroup k (GmAlg k) R =>
    (ofConv (u : WithConv (GmAlg k →ₐ[k] LaurentSeries R))
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k))).coeff (-1)) hf
  change (HahnSeries.ofPowerSeries ℤ R
      ((f : WithConv (GmAlg k →ₐ[k] PowerSeries R)).ofConv
        (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)))).coeff (-1) =
    (AddMonoidAlgebra.lift k (LaurentSeries R) ℤ _
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k))).coeff (-1) at h
  rw [AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul, PowerSeries.coeff_coe,
    if_pos (by decide : (-1 : ℤ) < 0)] at h
  exact zero_ne_one (h.trans (HahnSeries.coeff_single_same (-1 : ℤ) (1 : R)))

/-- The base point of the affine Grassmannian of `𝔾_m` is not invariant under the whole loop group:
the uniformizer moves it. -/
theorem basepoint_not_invariant (k : Type u) [Field k] :
    ¬ ∃ X : InvariantObject (grAction k (GmAlg k)),
      X.obj = ⟨basepoint k _⟩ := by
  rintro ⟨X, hX⟩
  have : Nontrivial (k ⧸ nilradical k) := Ideal.Quotient.nontrivial_iff.2 (by simp)
  have h := smul_obj (grPoints_map_smul k _) X (.of k k) (uniformizer k (k ⧸ nilradical k))
  rw [hX, map_basepoint] at h
  exact uniformizer_not_mem k _ ((smul_one_eq_iff k _ _).1 h)

end Grassmannian

section Transport

variable {M C : Type*} [Monoid M] [Category C] (A : Discrete M ⥤ (C ⥤ C)) [A.Monoidal] {X Y : C}
  (b : X ≅ Y)

theorem transport_one (q : (A.obj ⟨1⟩).obj Y ≅ Y)
    (hq : (Functor.LaxMonoidal.ε A).app Y ≫ q.hom = 𝟙 Y) :
    (Functor.LaxMonoidal.ε A).app X ≫ ((A.obj ⟨1⟩).mapIso b ≪≫ q ≪≫ b.symm).hom = 𝟙 X := by
  have h : b.hom ≫ (Functor.LaxMonoidal.ε A).app Y =
      (Functor.LaxMonoidal.ε A).app X ≫ (A.obj ⟨1⟩).map b.hom :=
    (Functor.LaxMonoidal.ε A).naturality _
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← reassoc_of% h, reassoc_of% hq]
  exact (congrArg (b.hom ≫ ·) (Category.id_comp b.inv)).trans b.hom_inv_id

theorem transport_mul {g h : M} (q : (A.obj ⟨g⟩).obj Y ≅ Y) (r : (A.obj ⟨h⟩).obj Y ≅ Y)
    (s : (A.obj ⟨g * h⟩).obj Y ≅ Y)
    (hq : (Functor.LaxMonoidal.μ A ⟨g⟩ ⟨h⟩).app Y ≫ s.hom = (A.obj ⟨h⟩).map q.hom ≫ r.hom) :
    (Functor.LaxMonoidal.μ A ⟨g⟩ ⟨h⟩).app X ≫
        ((A.obj ⟨g * h⟩).mapIso b ≪≫ s ≪≫ b.symm).hom =
      (A.obj ⟨h⟩).map ((A.obj ⟨g⟩).mapIso b ≪≫ q ≪≫ b.symm).hom ≫
        ((A.obj ⟨h⟩).mapIso b ≪≫ r ≪≫ b.symm).hom := by
  have h₁ : (A.obj ⟨h⟩).map ((A.obj ⟨g⟩).map b.hom) ≫ (Functor.LaxMonoidal.μ A ⟨g⟩ ⟨h⟩).app Y =
      (Functor.LaxMonoidal.μ A ⟨g⟩ ⟨h⟩).app X ≫ (A.obj ⟨g * h⟩).map b.hom :=
    (Functor.LaxMonoidal.μ A ⟨g⟩ ⟨h⟩).naturality _
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← reassoc_of% h₁, reassoc_of% hq]
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]

theorem transport_map {C C' : Type*} [Category C] [Category C'] {T : C ⥤ C'} {A : C ⥤ C}
    {A' : C' ⥤ C'} (c : A ⋙ T ≅ T ⋙ A') {X Y : C} {X' Y' : C'} (b : X ≅ Y) (b' : X' ≅ Y')
    (q : A.obj Y ≅ Y) (q' : A'.obj Y' ≅ Y') (i : T.obj X ⟶ X') (j : T.obj Y ⟶ Y')
    (hb : i ≫ b'.hom = T.map b.hom ≫ j)
    (hq : T.map q.hom ≫ j = c.hom.app Y ≫ A'.map j ≫ q'.hom) :
    T.map (A.mapIso b ≪≫ q ≪≫ b.symm).hom ≫ i =
      c.hom.app X ≫ A'.map i ≫ (A'.mapIso b' ≪≫ q' ≪≫ b'.symm).hom := by
  have h : T.map (A.map b.hom) ≫ c.hom.app Y = c.hom.app X ≫ A'.map (T.map b.hom) :=
    c.hom.naturality b.hom
  have hb' : T.map b.inv ≫ i = j ≫ b'.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hb, ← Functor.map_comp_assoc, b.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc, hb']
  rw [reassoc_of% hq, reassoc_of% h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hb]

end Transport

section Functors

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {V F : CommAlgCat.{u} k ⥤ Cat.{v, w}} {a : GroupPrestack.CategoryAction G F}
  (Φ : GroupPrestack.EquivariantFunctor (GroupPrestack.CategoryAction.trivial G V) a)
  (e : V.obj (.of k k))

/-- `Φ(e)|_R ≅ Φ_R(e|_R)`, along `j : k → R`. -/
def valueBaseChange {R : CommAlgCat.{u} k} (j : .of k k ⟶ R) :
    (F.map j).toFunctor.obj ((Φ.func _).obj e) ≅ (Φ.func R).obj ((V.map j).toFunctor.obj e) :=
  (Φ.baseChange j).app e

/-- `Φ_R(x) · g ≅ Φ_R(x)`: the group acts trivially on the source of `Φ`. -/
def valueEquiv {R : CommAlgCat.{u} k} (g : G.obj R) (x : V.obj R) :
    ((a.act R).obj ⟨g⟩).obj ((Φ.func R).obj x) ≅ (Φ.func R).obj x :=
  (Φ.equiv R g).app x

/-- The isomorphism of `g ∈ G(R)` on the value `Φ(e)`. -/
def valueIso {R : CommAlgCat.{u} k} (j : .of k k ⟶ R) (g : G.obj R) :
    ((a.act R).obj ⟨g⟩).obj ((F.map j).toFunctor.obj ((Φ.func _).obj e)) ≅
      (F.map j).toFunctor.obj ((Φ.func _).obj e) :=
  ((a.act R).obj ⟨g⟩).mapIso (valueBaseChange Φ e j) ≪≫ valueEquiv Φ g _ ≪≫
    (valueBaseChange Φ e j).symm

theorem valueIso_one {R : CommAlgCat.{u} k} (j : .of k k ⟶ R) :
    (Functor.LaxMonoidal.ε (a.act R)).app _ ≫ (valueIso Φ e j 1).hom = 𝟙 _ :=
  transport_one _ _ _ ((Φ.equiv_one R _).trans ((Φ.func R).map_id _))

theorem valueIso_mul {R : CommAlgCat.{u} k} (j : .of k k ⟶ R) (g h : G.obj R) :
    (Functor.LaxMonoidal.μ (a.act R) ⟨g⟩ ⟨h⟩).app _ ≫ (valueIso Φ e j (g * h)).hom =
      ((a.act R).obj ⟨h⟩).map (valueIso Φ e j g).hom ≫ (valueIso Φ e j h).hom :=
  transport_mul _ _ _ _ _ ((Φ.equiv_mul R g h _).trans (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) ((Φ.func R).map_id _)).trans (Category.comp_id _))))

theorem valueIso_map {R R' : CommAlgCat.{u} k} (j : .of k k ⟶ R) (f : R ⟶ R') (j' : .of k k ⟶ R')
    (h : j ≫ f = j') (p) (g : G.obj R) :
    (F.map f).toFunctor.map (valueIso Φ e j g).hom ≫ eqToHom p =
      (a.baseChange f g).hom.app _ ≫ ((a.act R').obj ⟨(G.map f).hom g⟩).map (eqToHom p) ≫
        (valueIso Φ e j' ((G.map f).hom g)).hom := by
  subst h
  have r : (V.map f).toFunctor.obj ((V.map j).toFunctor.obj e) =
    (V.map (j ≫ f)).toFunctor.obj e := by rw [Functor.map_comp]; rfl
  refine transport_map (a.baseChange f g) (valueBaseChange Φ e j) (valueBaseChange Φ e (j ≫ f))
    (valueEquiv Φ g _) (valueEquiv Φ ((G.map f).hom g) _) (eqToHom p)
    ((Φ.baseChange f).hom.app _ ≫ eqToHom (congrArg (Φ.func R').obj r)) ?_ ?_
  · refine (congrArg (eqToHom p ≫ ·) (Φ.baseChange_comp j f e)).trans ?_
    exact (eqToHom_trans_assoc _ _ _).trans (by rw [eqToHom_refl, Category.id_comp]; rfl)
  · let x := (V.map j).toFunctor.obj e
    have ht : ((GroupPrestack.CategoryAction.trivial G V).baseChange f g).hom.app x = 𝟙 _ := by
      dsimp only [GroupPrestack.CategoryAction.trivial, Iso.trans_hom, Iso.symm_hom,
        NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app]
      exact Category.comp_id _
    have h : (F.map f).toFunctor.map (valueEquiv Φ g x).hom ≫ (Φ.baseChange f).hom.app x =
        (a.baseChange f g).hom.app ((Φ.func R).obj x) ≫
          ((a.act R').obj ⟨(G.map f).hom g⟩).map ((Φ.baseChange f).hom.app x) ≫
            (valueEquiv Φ ((G.map f).hom g) ((V.map f).toFunctor.obj x)).hom := by
      refine Eq.trans ?_ (Φ.equiv_baseChange f g x)
      rw [ht]
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((Φ.func R').map_id _)).trans
        (Category.comp_id _)).symm
    have H : ∀ (y : V.obj R') (r : (V.map f).toFunctor.obj x = y),
        (F.map f).toFunctor.map (valueEquiv Φ g x).hom ≫
          (Φ.baseChange f).hom.app x ≫ eqToHom (congrArg (Φ.func R').obj r) =
        (a.baseChange f g).hom.app ((Φ.func R).obj x) ≫ ((a.act R').obj ⟨(G.map f).hom g⟩).map
          ((Φ.baseChange f).hom.app x ≫ eqToHom (congrArg (Φ.func R').obj r)) ≫
            (valueEquiv Φ ((G.map f).hom g) y).hom := by
      rintro _ rfl
      rw [eqToHom_refl]
      erw [Category.comp_id]
      exact h
    exact H _ r

/-- An equivariant functor `Φ` from a trivial action has invariant values. For `Φ : Vect → C` this
is the value at `k` of an object of `C^G = Hom_G(Vect, C)`. -/
def value : InvariantObject a where
  obj := (Φ.func _).obj e
  iso R g := valueIso Φ e _ g
  iso_one R := valueIso_one Φ e _
  iso_mul R g h := valueIso_mul Φ e _ g h
  iso_baseChange {R R'} f g := valueIso_map Φ e _ f _ (by ext) _ g

end Functors

section Generated

variable {S : Type*} [Category* S] [HasTerminal S] {D : S → Type (u + 1)}
  [∀ X, Category.{u} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] (F : FourFunctorFormalism S D) (e : D (⊤_ S)) {BunG : S}
  {Levi : Type*} {BunP BunM : Levi → S} (p : ∀ M, BunP M ⟶ BunG) (q : ∀ M, BunP M ⟶ BunM M)

/-- The parabolic induction of the trivial local system lies in the elliptic Hall category. -/
theorem ellipticHall_induced (M : Levi) : ellipticHall F e p q ((F.pushforwardProper (p M)).obj
    ((F.pullback (q M)).obj ((F.pullback (terminal.from (BunM M))).obj e))) :=
  fun _ _ h => h _ ⟨M, rfl⟩

/-- The elliptic Hall category is closed under all shifts. -/
theorem ellipticHall_shift {K : D BunG} (hK : ellipticHall F e p q K) (n : ℤ) :
    ellipticHall F e p q (K⟦n⟧) :=
  fun Q hQ h => Q.le_shift n _ (hK Q hQ h)

/-- The elliptic Hall category is closed under cones. -/
theorem ellipticHall_cone {T : Triangle (D BunG)} (hT : T ∈ distTriang _)
    (h₁ : ellipticHall F e p q T.obj₁) (h₂ : ellipticHall F e p q T.obj₂) :
    ellipticHall F e p q T.obj₃ :=
  fun Q hQ h => Q.ext_of_isTriangulatedClosed₃ T hT (h₁ Q hQ h) (h₂ Q hQ h)

/-- Every object of the elliptic Hall category has its shifts there. -/
theorem exists_ellipticHallCategory_shift (X : EllipticHallCategory F e p q) (n : ℤ) :
    ∃ Y : EllipticHallCategory F e p q, Nonempty (Y.obj ≅ X.obj⟦n⟧) :=
  ⟨⟨_, ellipticHall_shift F e p q X.property n⟩, ⟨Iso.refl _⟩⟩

end Generated

section FiniteGroup

open FiniteGroupSheaves

attribute [local instance] HasDerivedCategory.standard

variable (k : Type) [Field k] (Γ : Type) [Group Γ] [Fintype Γ] [Invertible (Fintype.card Γ : k)]

/-- The elliptic Hall category of a finite group `Γ`, over the component `BΓ` of the trivial bundle.
The only Levi subgroup is `Γ` itself, with the identity of `BΓ` on both sides. -/
abbrev finiteHall (e : OneMap.Sheaves (DB k Γ) (DPoint k) (⊤_ Bool)) :
    ObjectProperty (OneMap.Sheaves (DB k Γ) (DPoint k) false) :=
  ellipticHall (fourFunctors k Γ) e (fun _ : Unit => 𝟙 false) (fun _ : Unit => 𝟙 false)

/-- The field `k` as a sheaf on the point. -/
def coefficients : OneMap.Sheaves (DB k Γ) (DPoint k) (⊤_ Bool) :=
  ((fourFunctors k Γ).pullback (homOfLE (Bool.le_true _))).obj
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k k))

/-- The trivial local system, in degree `0`, lies in the elliptic Hall category of `Γ`. -/
theorem finiteHall_trivial :
    finiteHall k Γ (coefficients k Γ) (sheaf 0 ((Rep.trivialFunctor k Γ).obj (.of k k))) := by
  have e : ((fourFunctors k Γ).pullback (terminal.from false)).obj (coefficients k Γ) ≅
      sheaf 0 ((Rep.trivialFunctor k Γ).obj (.of k k)) :=
    ((fourFunctors k Γ).pullbackComp (terminal.from false)
      (homOfLE (Bool.le_true (⊤_ Bool)))).symm.app _ ≪≫ pullbackSingleIso 0 _
  exact fun Q hQ h => Q.prop_of_iso e (h _ ⟨(), rfl⟩)

/-- A local system of rank one on `BΓ` with non-trivial monodromy does not lie in the elliptic Hall
category of `Γ`, in any degree and for any coefficients: trivial local systems do not generate all
sheaves. -/
theorem not_finiteHall_line {χ : Γ →* kˣ} (hχ : χ ≠ 1) (n : ℤ)
    (e : OneMap.Sheaves (DB k Γ) (DPoint k) (⊤_ Bool)) : ¬ finiteHall k Γ e (sheaf n (line χ)) := by
  refine not_localizingClosure_line hχ n ?_
  rintro _ ⟨_, rfl⟩
  change (((fourFunctors k Γ).pullback toPoint).essImage)
    (((fourFunctors k Γ).pullback (terminal.from false)).obj e)
  have h : ∀ (x : Bool) (hx : x = true) (f : false ⟶ x) (e : OneMap.Sheaves (DB k Γ) (DPoint k) x),
      ((fourFunctors k Γ).pullback toPoint).essImage (((fourFunctors k Γ).pullback f).obj e) := by
    rintro _ rfl f e
    exact Functor.obj_mem_essImage _ _
  exact h _ (top_le_iff.1 (leOfHom (terminal.from true))) _ _

end FiniteGroup

end

end EllipticHallSanity
