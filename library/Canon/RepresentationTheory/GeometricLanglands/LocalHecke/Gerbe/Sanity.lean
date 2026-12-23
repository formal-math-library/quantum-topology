import Canon.RepresentationTheory.GeometricLanglands.LocalHecke.Gerbe
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

universe u v

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj
open scoped MonoidalLeftAction

namespace LocalHeckeGerbeSanity

section Hecke

variable {K G : Type*} [Group K] [Group G] (i : K →* G)

/-- Isomorphism classes of `Hecke` are double cosets: `g ⟶ g'` iff `g' ∈ i(K) g i(K)`.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_nonempty_hom_iff (g g' : G) :
    Nonempty (ActionCategory.objEquiv (K × K) i.TwoSided g ⟶
      ActionCategory.objEquiv (K × K) i.TwoSided g') ↔ ∃ a b : K, i a * g * (i b)⁻¹ = g' := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨⟨a, b⟩, h⟩ : {m : K × K // m • (show i.TwoSided from g) = g'} := f
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(⟨(a, b), h⟩ : {m : K × K // m • (show i.TwoSided from g) = g'})⟩

/-- The point `1` of `Hecke` of `id` on `ℤ/2`. -/
abbrev oneZ2 : (MonoidHom.id (Multiplicative (ZMod 2))).TwoSided := (1 : Multiplicative (ZMod 2))

/-- In `Hecke` of `id` on `ℤ/2`, `(1, t)` does not fix `1`: the right factor acts, by `i(b)⁻¹`.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_right_factor_acts :
    ((1, Multiplicative.ofAdd 1) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) • oneZ2 ≠
      oneZ2 := by
  show ((1 : Multiplicative (ZMod 2)) * 1 * (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ :
    Multiplicative (ZMod 2)) ≠ (1 : Multiplicative (ZMod 2))
  decide

/-- The legs of `Hecke → BK × BK` send `(a, b)` to `a` and `b`, in this order.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_legs_map {x y : i.HeckeGroupoid} (f : x ⟶ y) :
    (MonoidHom.HeckeGroupoid.legs i).map f =
      ((show K × K from f.val).1, (show K × K from f.val).2) :=
  rfl

/-- The unit `BK → Hecke` followed by the legs is the diagonal `BK → BK × BK`.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_unit_legs :
    MonoidHom.HeckeGroupoid.unit i ⋙ MonoidHom.HeckeGroupoid.legs i =
      Functor.diag (SingleObj K) :=
  rfl

/-- Convolution is compatible with the outer legs: `(a, b, c) ↦ (a, c)`, the first leg of the first
factor and the second leg of the second.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_conv_legs {x y : MonoidHom.HeckeGroupoid.Composable i} (f : x ⟶ y) :
    (MonoidHom.HeckeGroupoid.legs i).map ((MonoidHom.HeckeGroupoid.conv i).map f) =
      ((show K × K × K from f.val).1, (show K × K × K from f.val).2.2) :=
  rfl

/-- Unit laws on objects: convolution with the unit point `1` is the identity,
`conv (1, g) = g = conv (g, 1)`.
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_conv_unit_obj (g : G) :
    (MonoidHom.HeckeGroupoid.conv i).obj
        (ActionCategory.objEquiv (K × K × K) i.TwoSidedPair ((1, g) : G × G)) =
      ActionCategory.objEquiv (K × K) i.TwoSided g ∧
    (MonoidHom.HeckeGroupoid.conv i).obj
        (ActionCategory.objEquiv (K × K × K) i.TwoSidedPair ((g, 1) : G × G)) =
      ActionCategory.objEquiv (K × K) i.TwoSided g :=
  ⟨congrArg (ActionCategory.objEquiv (K × K) i.TwoSided) (_root_.one_mul g),
    congrArg (ActionCategory.objEquiv (K × K) i.TwoSided) (_root_.mul_one g)⟩

end Hecke

section HeckeDegenerate

/-- Degenerate case: for the trivial homomorphism `i = 1`, `Hecke` is discrete: `g ⟶ g'` iff
`g = g'` (`π₀ = G`).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
theorem heckeGroupoid_one_discrete {K G : Type*} [Group K] [Group G] (g g' : G) :
    Nonempty (ActionCategory.objEquiv (K × K) (1 : K →* G).TwoSided g ⟶
      ActionCategory.objEquiv (K × K) (1 : K →* G).TwoSided g') ↔ g = g' := by
  rw [heckeGroupoid_nonempty_hom_iff]
  simp only [MonoidHom.one_apply, inv_one, _root_.one_mul, _root_.mul_one, exists_const]

end HeckeDegenerate

section LocalHecke

open HopfAlgebra AlgebraicGeometry

variable (k : Type) [Field k]

/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`, `𝔾_m = Spec k[T, T⁻¹]`. -/
def ev {R : Type*} [CommRing R] [Algebra k R] (g : Points k (LaurentPolynomial k) R) : R :=
  (g : WithConv (LaurentPolynomial k →ₐ[k] R)).ofConv (LaurentPolynomial.T 1)

variable {k} in
/-- `(fg)(T) = f(T) g(T)` (`T` is group-like). -/
theorem ev_mul {R : Type*} [CommRing R] [Algebra k R] (f g : Points k (LaurentPolynomial k) R) :
    ev k (f * g) = ev k f * ev k g := by
  simp only [ev, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

variable {k} in
/-- `g(T) g⁻¹(T) = 1`. -/
theorem ev_mul_inv {R : Type*} [CommRing R] [Algebra k R] (g : Points k (LaurentPolynomial k) R) :
    ev k g * ev k g⁻¹ = 1 := by
  rw [← ev_mul, _root_.mul_inv_cancel]
  simp only [ev, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

/-- The loop `t ∈ 𝔾_m(k((t)))`, `T ↦ t`. -/
def tLoop : LoopGroup k (LaurentPolynomial k) k :=
  Points.ofAlgHom k (LaurentPolynomial k) (AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    { toFun := fun n => HahnSeries.single n.toAdd 1
      map_one' := by simp only [toAdd_one, HahnSeries.single_zero_one]
      map_mul' := fun a b => by
        simp only [toAdd_mul, HahnSeries.single_mul_single, _root_.mul_one] })

/-- `t(T) = t`. -/
theorem ev_tLoop : ev k (tLoop k) = HahnSeries.single 1 1 := by
  change AddMonoidAlgebra.lift k (LaurentSeries k) ℤ _ (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, _root_.one_mul]
  rfl

/-- Test (`π₀ Hecke^loc_{𝔾_m} = ℤ`, valuation): in `L⁺𝔾_m \ L𝔾_m / L⁺𝔾_m` over a field `k`, the
points `1` and `t` are not isomorphic, since `t = a(t) b(t)⁻¹` with `a, b ∈ k[[t]]^×` would have
valuation `0`.
Catalogue: rt-con-local-hecke-stack-2. -/
theorem localHeckeStack_one_not_iso_t :
    ¬ Nonempty ((ActionCategory.objEquiv _ _ (1 : LoopGroup k (LaurentPolynomial k) k) :
        LoopGroup.LocalHeckeStack k (LaurentPolynomial k) k) ⟶
      ActionCategory.objEquiv _ _ (tLoop k)) := by
  rw [heckeGroupoid_nonempty_hom_iff]
  rintro ⟨a, b, h⟩
  have h' : tLoop k * ArcGroup.toLoopGroup k _ k b = ArcGroup.toLoopGroup k _ k a := by
    rw [← h, _root_.mul_one, inv_mul_cancel_right]
  have h0 := congrArg (fun x => (ev k x).coeff 0) h'
  simp only [ev_mul, ev_tLoop] at h0
  change (HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k (ev k b)).coeff 0 =
    (HahnSeries.ofPowerSeries ℤ k (ev k a)).coeff ((0 : ℕ) : ℤ) at h0
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← Nat.cast_zero (R := ℤ),
    HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, PowerSeries.constantCoeff_X, zero_mul] at h0
  exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, ev_mul_inv, map_one]) h0.symm

end LocalHecke

section Spectral

/-- Agreement: the `hecke` of a Hecke correspondence is `localSpectralHeckeStack` of `toMer`.
Catalogue: rt-def-local-hecke-stack. -/
theorem heckeCorrespondence_hecke_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {L : C} (H : HeckeCorrespondence L) [HasPullback H.toMer H.toMer] :
    Nonempty (H.hecke ≅ localSpectralHeckeStack H.toMer) :=
  ⟨H.isPullback_hecke.isoPullback⟩

/-- Over a point, `Hecke^{spec,loc} = LS^reg × LS^reg`: for `Bool → pt` it has `4` points.
Catalogue: rt-def-local-hecke-stack. -/
theorem localSpectralHeckeStack_over_point :
    Nat.card (localSpectralHeckeStack (TypeCat.ofHom fun _ : Bool => PUnit.unit)) = 4 :=
  (Nat.card_congr (Types.pullbackIsoPullback _ _).toEquiv).trans
    (by rw [Nat.card_eq_fintype_card]; rfl)

/-- For an isomorphism `LS^reg = LS`, only trivial modifications: `Hecke(𝟙 Bool)` has `2` points.
Catalogue: rt-def-local-hecke-stack. -/
theorem localSpectralHeckeStack_id : Nat.card (localSpectralHeckeStack (𝟙 Bool)) = 2 :=
  (Nat.card_congr (Types.pullbackIsoPullback _ _).toEquiv).trans
    (by rw [Nat.card_eq_fintype_card]; rfl)

end Spectral

section Fibre

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {A B : C} [GrpObj A] [GrpObj B]
  (r : A ⟶ B) [IsMonHom r] [HasPullback r r] [HasPullback r η[B]]

/-- The difference map sends `(1, a)` to `a` (not `a⁻¹`).
Catalogue: rt-con-local-hecke-stack-2. -/
theorem kernelPairDifference_one_left {W : C} (a : W ⟶ A) (h : (1 : W ⟶ A) ≫ r = a ≫ r) :
    pullback.lift 1 a h ≫ GrpObj.kernelPairDifference r ≫ pullback.fst r η[B] = a := by
  rw [GrpObj.kernelPairDifference, pullback.lift_fst, GrpObj.comp_div, pullback.lift_snd,
    pullback.lift_fst, div_one]

variable {X Y : C} (j : X ⟶ Y) (u : X ⟶ A) (v : Y ⟶ B) (w : j ≫ v = u ≫ r) [HasPullback j j]

/-- (8.39) sends the modification `(x₁, x₂)` to the class `u(x₂) u(x₁)⁻¹`.
Catalogue: rt-con-local-hecke-stack-2. -/
theorem heckeToGerbeFibre_lift {W : C} (x₁ x₂ : W ⟶ X) (h : x₁ ≫ j = x₂ ≫ j) :
    pullback.lift x₁ x₂ h ≫ GrpObj.heckeToGerbeFibre j r u v w ≫ pullback.fst r η[B] =
      x₂ ≫ u / x₁ ≫ u := by
  simp only [GrpObj.heckeToGerbeFibre, GrpObj.kernelPairDifference, pullback.map,
    Category.assoc, pullback.lift_fst, GrpObj.comp_div, pullback.lift_snd_assoc,
    pullback.lift_fst_assoc, pullback.lift_snd]

/-- Trivial modifications (the diagonal) go to the unit gerbe.
Catalogue: rt-con-local-hecke-stack-2. -/
theorem heckeToGerbeFibre_diagonal {W : C} (x : W ⟶ X) :
    pullback.lift x x rfl ≫ GrpObj.heckeToGerbeFibre j r u v w ≫ pullback.fst r η[B] = 1 := by
  rw [heckeToGerbeFibre_lift, div_self']

end Fibre

section Gerbe

variable {A G : Type*} [CommGroup A] [Group G] (𝒢 : MultiplicativeGerbe.{u, v} A G)

/-- Every automorphism group of a banded gerbe is `A` (the band is an isomorphism).
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem multiplicativeGerbe_card_aut (x : 𝒢.Tot) : Nat.card (Aut x) = Nat.card A :=
  Nat.card_congr (𝒢.band x).toEquiv.symm

/-- Multiplicativity of the band: `a ⊗ 𝟙_y` is the band `a` of `x ⊗ y`.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem multiplicativeGerbe_band_whisker (x y : 𝒢.Tot) (a : A) :
    tensorIso (𝒢.band x a) (Iso.refl y) = 𝒢.band (x ⊗ y) a := by
  have h := 𝒢.band_tensor x y a 1
  rw [map_one, _root_.mul_one] at h
  exact h

variable {K : Type*} [Group K] {i : K →* G} (T : 𝒢.Trivialization i)

/-- The trivialisation is multiplicative: `s(k) ⊗ s(k') ≅ s(k k')`.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem trivialization_tensor (k k' : K) :
    Nonempty (T.sect.obj ⟨k⟩ ⊗ T.sect.obj ⟨k'⟩ ≅ T.sect.obj ⟨k * k'⟩) :=
  ⟨Functor.Monoidal.μIso T.sect ⟨k⟩ ⟨k'⟩⟩

/-- The trivialisation at `1 ∈ K` lies over `1 ∈ G`.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem trivialization_proj_one : 𝒢.proj.obj (T.sect.obj ⟨1⟩) = ⟨1⟩ := by
  rw [T.proj_sect, map_one]

end Gerbe

/-- Exclusion: for a nontrivial band `A`, no multiplicative `A`-gerbe on `G` has total groupoid
`Discrete G` (the band makes `Aut x ≅ A` nontrivial).
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem multiplicativeGerbe_not_discrete {A G : Type*} [CommGroup A] [Group G] [Nontrivial A]
    (𝒢 : MultiplicativeGerbe.{u, v} A G) : IsEmpty (𝒢.Tot ≌ Discrete G) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, -⟩ := 𝒢.exists_obj 1
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have h : (𝒢.band x a).hom = 𝟙 x := e.functor.map_injective (Subsingleton.elim _ _)
  exact ha ((𝒢.band x).injective ((Iso.ext h).trans (map_one (𝒢.band x)).symm))

section TwistedGerbe

/-- `G = ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

/-- The band `μ₂ ≅ ℤ/2`, written multiplicatively. -/
abbrev Mu2 := Multiplicative (ZMod 2)

/-- The 3-cocycle `ω(a, b, c) = (-1)^(a₁ b₂ c₂)` of `G` with values in `μ₂`. -/
def omega (a b c : V4) : Mu2 :=
  Multiplicative.ofAdd ((Multiplicative.toAdd a).1 * (Multiplicative.toAdd b).2 *
    (Multiplicative.toAdd c).2)

/-- The objects of the twisted gerbe, one for each point of `G`. -/
structure TwTot where
  /-- The point of `G`. -/ as : V4

/-- A morphism of the twisted gerbe, an element of `μ₂` between equal points. -/
@[ext] structure TwHom (x y : TwTot) where
  /-- The points agree. -/ eq : x.as = y.as
  /-- The band component. -/ val : Mu2

/-- The total groupoid `G × Bμ₂` of the twisted gerbe. -/
instance : Groupoid TwTot where
  Hom := TwHom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.val * g.val⟩
  inv f := ⟨f.eq.symm, f.val⁻¹⟩
  id_comp f := TwHom.ext (_root_.one_mul f.val)
  comp_id f := TwHom.ext (_root_.mul_one f.val)
  assoc f g h := TwHom.ext (_root_.mul_assoc f.val g.val h.val)
  inv_comp f := TwHom.ext (_root_.inv_mul_cancel f.val)
  comp_inv f := TwHom.ext (_root_.mul_inv_cancel f.val)

/-- The twisted monoidal structure, associator `ω` and identity unitors. -/
instance : MonoidalCategory TwTot where
  tensorObj x y := ⟨x.as * y.as⟩
  whiskerLeft x _ _ f := ⟨congrArg (x.as * ·) f.eq, f.val⟩
  whiskerRight f y := ⟨congrArg (· * y.as) f.eq, f.val⟩
  tensorHom f g := ⟨congrArg₂ (· * ·) f.eq g.eq, f.val * g.val⟩
  tensorUnit := ⟨1⟩
  associator x y z :=
    { hom := ⟨_root_.mul_assoc x.as y.as z.as, omega x.as y.as z.as⟩
      inv := ⟨(_root_.mul_assoc x.as y.as z.as).symm, (omega x.as y.as z.as)⁻¹⟩
      hom_inv_id := TwHom.ext (_root_.mul_inv_cancel _)
      inv_hom_id := TwHom.ext (_root_.inv_mul_cancel _) }
  leftUnitor x :=
    { hom := ⟨_root_.one_mul x.as, 1⟩
      inv := ⟨(_root_.one_mul x.as).symm, 1⟩
      hom_inv_id := TwHom.ext (_root_.mul_one 1)
      inv_hom_id := TwHom.ext (_root_.mul_one 1) }
  rightUnitor x :=
    { hom := ⟨_root_.mul_one x.as, 1⟩
      inv := ⟨(_root_.mul_one x.as).symm, 1⟩
      hom_inv_id := TwHom.ext (_root_.mul_one 1)
      inv_hom_id := TwHom.ext (_root_.mul_one 1) }
  tensorHom_def _ _ := TwHom.ext rfl
  id_tensorHom_id _ _ := TwHom.ext (_root_.mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := TwHom.ext (_root_.mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := TwHom.ext rfl
  id_whiskerRight _ _ := TwHom.ext rfl
  associator_naturality f₁ f₂ f₃ := TwHom.ext (by
    change f₁.val * f₂.val * f₃.val * omega _ _ _ = omega _ _ _ * (f₁.val * (f₂.val * f₃.val))
    rw [f₁.eq, f₂.eq, f₃.eq]
    ac_rfl)
  leftUnitor_naturality f := TwHom.ext ((_root_.mul_one f.val).trans (_root_.one_mul f.val).symm)
  rightUnitor_naturality f := TwHom.ext ((_root_.mul_one f.val).trans (_root_.one_mul f.val).symm)
  pentagon w x y z := TwHom.ext (by
    change omega _ _ _ * (omega _ _ _ * omega _ _ _) = omega _ _ _ * omega _ _ _
    simp only [omega, ← ofAdd_add, toAdd_mul, Prod.fst_add, Prod.snd_add]
    congr 1
    ring)
  triangle x y := TwHom.ext (by
    change omega _ _ _ * 1 = 1
    simp only [omega, toAdd_one, Prod.snd_zero, mul_zero, zero_mul, ofAdd_zero, _root_.mul_one])

/-- The projection `G × Bμ₂ → Discrete G`. -/
def twProj : TwTot ⥤ Discrete V4 where
  obj x := ⟨x.as⟩
  map f := Discrete.eqToHom (TwHom.eq f)

/-- The projection is strictly monoidal. -/
instance : twProj.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := Subsingleton.elim _ _
      μIso_hom_natural_right _ _ := Subsingleton.elim _ _
      associativity _ _ _ := Subsingleton.elim _ _
      left_unitality _ := Subsingleton.elim _ _
      right_unitality _ := Subsingleton.elim _ _ }

/-- The band `μ₂ ≃* Aut x`, `a ↦ (refl, a)`. -/
def twBand (x : TwTot) : Mu2 ≃* Aut x where
  toFun a := ⟨⟨rfl, a⟩, ⟨rfl, a⁻¹⟩, TwHom.ext (_root_.mul_inv_cancel a),
    TwHom.ext (_root_.inv_mul_cancel a)⟩
  invFun f := TwHom.val f.hom
  left_inv _ := rfl
  right_inv _ := Iso.ext (TwHom.ext rfl)
  map_mul' a b := Iso.ext (TwHom.ext (_root_.mul_comm a b))

/-- Model (non-split): the multiplicative `μ₂`-gerbe on `G = ℤ/2 × ℤ/2` whose associator is the
3-cocycle `ω(a, b, c) = (-1)^(a₁ b₂ c₂)`, a nonzero class in `H³(G, μ₂)`. -/
def twistedGerbe : MultiplicativeGerbe.{0, 0} Mu2 V4 where
  Tot := TwTot
  proj := twProj
  band := twBand
  exists_obj g := ⟨⟨g⟩, rfl⟩
  nonempty_iso x y h :=
    ⟨{ hom := ⟨congrArg Discrete.as h, 1⟩
       inv := ⟨(congrArg Discrete.as h).symm, 1⟩
       hom_inv_id := TwHom.ext (_root_.mul_one 1)
       inv_hom_id := TwHom.ext (_root_.mul_one 1) }⟩
  band_natural f a := Iso.ext (TwHom.ext (by
    have h : TwHom.val f.inv * TwHom.val f.hom = 1 := congrArg TwHom.val f.inv_hom_id
    change TwHom.val f.inv * (a * TwHom.val f.hom) = a
    rw [_root_.mul_left_comm, h, _root_.mul_one]))
  band_tensor _ _ _ _ := Iso.ext (TwHom.ext rfl)

/-- In the twisted gerbe, band components of composites multiply. -/
theorem twistedGerbe_comp_val {x y z : twistedGerbe.Tot} (f : x ⟶ y) (g : y ⟶ z) :
    TwHom.val (f ≫ g) = TwHom.val f * TwHom.val g := rfl

/-- In the twisted gerbe, the band component of the associator is `ω`. -/
theorem twistedGerbe_associator_val (x y z : twistedGerbe.Tot) :
    TwHom.val (α_ x y z).hom = omega (TwTot.as x) (TwTot.as y) (TwTot.as z) := rfl

/-- In the twisted gerbe, whiskering keeps the band component. -/
theorem twistedGerbe_whisker_val {x y : twistedGerbe.Tot} (f : x ⟶ y) (w : twistedGerbe.Tot) :
    TwHom.val (f ▷ w) = TwHom.val f ∧ TwHom.val (w ◁ f) = TwHom.val f := ⟨rfl, rfl⟩

/-- In the twisted gerbe, the unitors have band component `1`. -/
theorem twistedGerbe_unitor_val (w : twistedGerbe.Tot) :
    TwHom.val (λ_ w).hom = 1 ∧ TwHom.val (ρ_ w).hom = 1 := ⟨rfl, rfl⟩

/-- The first factor `ℤ/2 → ℤ/2 × ℤ/2`, on which `ω` vanishes. -/
abbrev inlV4 : Mu2 →* V4 := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))

/-- `ω` vanishes on the first factor (`b₂ = 0`). -/
theorem omega_inl (a b c : Mu2) : omega (inlV4 a) (inlV4 b) (inlV4 c) = 1 := by
  simp only [omega, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.inl_apply,
    mul_zero, ofAdd_zero]

/-- The section `k ↦ (k, 0)` over the first factor. -/
def twSect : Discrete Mu2 ⥤ TwTot where
  obj k := ⟨inlV4 k.as⟩
  map f := ⟨congrArg inlV4 (Discrete.eq_of_hom f), 1⟩
  map_id _ := rfl
  map_comp _ _ := TwHom.ext (_root_.mul_one 1).symm

/-- The section is monoidal, because `ω` vanishes on the first factor. -/
instance : twSect.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := ⟨(map_one inlV4).symm, 1⟩, inv := ⟨map_one inlV4, 1⟩
          hom_inv_id := TwHom.ext (_root_.mul_one 1), inv_hom_id := TwHom.ext (_root_.mul_one 1) }
      μIso k k' :=
        { hom := ⟨(map_mul inlV4 k.as k'.as).symm, 1⟩, inv := ⟨map_mul inlV4 k.as k'.as, 1⟩
          hom_inv_id := TwHom.ext (_root_.mul_one 1), inv_hom_id := TwHom.ext (_root_.mul_one 1) }
      μIso_hom_natural_left _ _ := TwHom.ext rfl
      μIso_hom_natural_right _ _ := TwHom.ext rfl
      associativity k k' k'' := TwHom.ext (by
        change 1 * 1 * 1 = omega (inlV4 k.as) (inlV4 k'.as) (inlV4 k''.as) * (1 * 1)
        rw [omega_inl, _root_.mul_one, _root_.mul_one, _root_.mul_one])
      left_unitality _ := TwHom.ext rfl
      right_unitality _ := TwHom.ext rfl }

/-- Model: the multiplicative trivialisation of `twistedGerbe` over the first factor
`ℤ/2 → ℤ/2 × ℤ/2`, where the class of `ω` restricts to zero. -/
def twistedGerbeTrivialization : twistedGerbe.Trivialization inlV4 where
  sect := twSect
  sect_monoidal := (inferInstance : twSect.Monoidal)
  proj_sect _ := rfl

/-- The twisted gerbe is not split: it has no multiplicative trivialisation over all of `G`
(`ω(g, g, g) = -1` at `g = (1, 1)`, while a coboundary is `1` there, since `g² = 1`).
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem twistedGerbe_not_split : IsEmpty (twistedGerbe.Trivialization (MonoidHom.id V4)) := by
  refine ⟨fun T => ?_⟩
  let X : Discrete V4 := ⟨Multiplicative.ofAdd (1, 1)⟩
  have hobj : ∀ g, (T.sect.obj ⟨g⟩).as = g := fun g => congrArg Discrete.as (T.proj_sect g)
  have hmap : ∀ {Y Z : Discrete V4} (f : Y ⟶ Z), TwHom.val (T.sect.map f) = 1 := by
    rintro ⟨y⟩ ⟨z⟩ f
    obtain rfl : y = z := Discrete.eq_of_hom f
    rw [Subsingleton.elim f (𝟙 _), T.sect.map_id]
    rfl
  have e : X ⊗ X = 𝟙_ (Discrete V4) := Discrete.ext (by decide)
  have kl : ∀ Y, Y = 𝟙_ (Discrete V4) →
      TwHom.val (Functor.LaxMonoidal.μ T.sect Y X) =
        TwHom.val (Functor.LaxMonoidal.μ T.sect (𝟙_ _) X) := by rintro _ rfl; rfl
  have kr : ∀ Y, Y = 𝟙_ (Discrete V4) →
      TwHom.val (Functor.LaxMonoidal.μ T.sect X Y) =
        TwHom.val (Functor.LaxMonoidal.μ T.sect X (𝟙_ _)) := by rintro _ rfl; rfl
  have ha := congrArg TwHom.val (Functor.LaxMonoidal.associativity T.sect X X X)
  have hl := congrArg TwHom.val (Functor.LaxMonoidal.left_unitality T.sect X)
  have hr := congrArg TwHom.val (Functor.LaxMonoidal.right_unitality T.sect X)
  simp only [twistedGerbe_comp_val, twistedGerbe_associator_val, twistedGerbe_whisker_val,
    twistedGerbe_unitor_val, hmap, _root_.mul_one] at ha hl hr
  rw [kl _ e, kr _ e, hobj] at ha
  have hlr : TwHom.val (Functor.LaxMonoidal.μ T.sect (𝟙_ _) X) =
      TwHom.val (Functor.LaxMonoidal.μ T.sect X (𝟙_ _)) :=
    _root_.mul_left_cancel (hl.symm.trans hr)
  rw [hlr, _root_.mul_comm (omega _ _ _), _root_.mul_assoc] at ha
  exact absurd (_root_.left_eq_mul.mp (_root_.mul_left_cancel ha)) (by decide)

end TwistedGerbe

section SplitGerbe

/-- The objects of the split gerbe `G × BA`, one for each point of `G`. -/
structure SpTot (A G : Type) [CommGroup A] [Group G] where
  /-- The point of `G`. -/ as : G

variable {A G : Type} [CommGroup A] [Group G]

/-- A morphism of the split gerbe, an element of `A` between equal points. -/
@[ext] structure SpHom (x y : SpTot A G) where
  /-- The points agree. -/ eq : x.as = y.as
  /-- The band component. -/ val : A

/-- The total groupoid `G × BA` of the split gerbe. -/
instance : Groupoid (SpTot A G) where
  Hom := SpHom
  id _ := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.val * g.val⟩
  inv f := ⟨f.eq.symm, f.val⁻¹⟩
  id_comp f := SpHom.ext (_root_.one_mul f.val)
  comp_id f := SpHom.ext (_root_.mul_one f.val)
  assoc f g h := SpHom.ext (_root_.mul_assoc f.val g.val h.val)
  inv_comp f := SpHom.ext (_root_.inv_mul_cancel f.val)
  comp_inv f := SpHom.ext (_root_.mul_inv_cancel f.val)

/-- The split monoidal structure, with identity associator and unitors. -/
instance : MonoidalCategory (SpTot A G) where
  tensorObj x y := ⟨x.as * y.as⟩
  whiskerLeft x _ _ f := ⟨congrArg (x.as * ·) f.eq, f.val⟩
  whiskerRight f y := ⟨congrArg (· * y.as) f.eq, f.val⟩
  tensorHom f g := ⟨congrArg₂ (· * ·) f.eq g.eq, f.val * g.val⟩
  tensorUnit := ⟨1⟩
  associator x y z :=
    { hom := ⟨_root_.mul_assoc x.as y.as z.as, 1⟩
      inv := ⟨(_root_.mul_assoc x.as y.as z.as).symm, 1⟩
      hom_inv_id := SpHom.ext (_root_.mul_one 1)
      inv_hom_id := SpHom.ext (_root_.mul_one 1) }
  leftUnitor x :=
    { hom := ⟨_root_.one_mul x.as, 1⟩
      inv := ⟨(_root_.one_mul x.as).symm, 1⟩
      hom_inv_id := SpHom.ext (_root_.mul_one 1)
      inv_hom_id := SpHom.ext (_root_.mul_one 1) }
  rightUnitor x :=
    { hom := ⟨_root_.mul_one x.as, 1⟩
      inv := ⟨(_root_.mul_one x.as).symm, 1⟩
      hom_inv_id := SpHom.ext (_root_.mul_one 1)
      inv_hom_id := SpHom.ext (_root_.mul_one 1) }
  tensorHom_def _ _ := SpHom.ext rfl
  id_tensorHom_id _ _ := SpHom.ext (_root_.mul_one 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := SpHom.ext (_root_.mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := SpHom.ext rfl
  id_whiskerRight _ _ := SpHom.ext rfl
  associator_naturality f₁ f₂ f₃ := SpHom.ext (by
    change f₁.val * f₂.val * f₃.val * 1 = 1 * (f₁.val * (f₂.val * f₃.val))
    rw [_root_.mul_one, _root_.one_mul, _root_.mul_assoc])
  leftUnitor_naturality f := SpHom.ext ((_root_.mul_one f.val).trans (_root_.one_mul f.val).symm)
  rightUnitor_naturality f := SpHom.ext ((_root_.mul_one f.val).trans (_root_.one_mul f.val).symm)
  pentagon w x y z := SpHom.ext (by
    change (1 : A) * (1 * 1) = 1 * 1
    rw [_root_.mul_one, _root_.mul_one])
  triangle x y := SpHom.ext (_root_.mul_one 1)

/-- The projection `G × BA → Discrete G`. -/
def spProj : SpTot A G ⥤ Discrete G where
  obj x := ⟨x.as⟩
  map f := Discrete.eqToHom (SpHom.eq f)

/-- The projection is strictly monoidal. -/
instance : (spProj (A := A) (G := G)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := Subsingleton.elim _ _
      μIso_hom_natural_right _ _ := Subsingleton.elim _ _
      associativity _ _ _ := Subsingleton.elim _ _
      left_unitality _ := Subsingleton.elim _ _
      right_unitality _ := Subsingleton.elim _ _ }

/-- The band `A ≃* Aut x`, `a ↦ (refl, a)`. -/
def spBand (x : SpTot A G) : A ≃* Aut x where
  toFun a := ⟨⟨rfl, a⟩, ⟨rfl, a⁻¹⟩, SpHom.ext (_root_.mul_inv_cancel a),
    SpHom.ext (_root_.inv_mul_cancel a)⟩
  invFun f := SpHom.val f.hom
  left_inv _ := rfl
  right_inv _ := Iso.ext (SpHom.ext rfl)
  map_mul' a b := Iso.ext (SpHom.ext (_root_.mul_comm a b))

variable (A G) in
/-- The split multiplicative `A`-gerbe `G × BA` on `G` (trivial associator). -/
def splitGerbe : MultiplicativeGerbe.{0, 0} A G where
  Tot := SpTot A G
  proj := spProj
  band := spBand
  exists_obj g := ⟨⟨g⟩, rfl⟩
  nonempty_iso x y h :=
    ⟨{ hom := ⟨congrArg Discrete.as h, 1⟩
       inv := ⟨(congrArg Discrete.as h).symm, 1⟩
       hom_inv_id := SpHom.ext (_root_.mul_one 1)
       inv_hom_id := SpHom.ext (_root_.mul_one 1) }⟩
  band_natural f a := Iso.ext (SpHom.ext (by
    have h : SpHom.val f.inv * SpHom.val f.hom = 1 := congrArg SpHom.val f.inv_hom_id
    change SpHom.val f.inv * (a * SpHom.val f.hom) = a
    rw [_root_.mul_left_comm, h, _root_.mul_one]))
  band_tensor _ _ _ _ := Iso.ext (SpHom.ext rfl)

variable {K : Type} [Group K] (i : K →* G)

/-- The section `k ↦ i(k)` of the split gerbe over `i`. -/
def spSect : Discrete K ⥤ SpTot A G where
  obj k := ⟨i k.as⟩
  map f := ⟨congrArg i (Discrete.eq_of_hom f), 1⟩
  map_id _ := rfl
  map_comp _ _ := SpHom.ext (_root_.mul_one 1).symm

/-- The section is monoidal (the associator is trivial). -/
instance : (spSect (A := A) i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := ⟨(map_one i).symm, 1⟩, inv := ⟨map_one i, 1⟩
          hom_inv_id := SpHom.ext (_root_.mul_one 1), inv_hom_id := SpHom.ext (_root_.mul_one 1) }
      μIso k k' :=
        { hom := ⟨(map_mul i k.as k'.as).symm, 1⟩, inv := ⟨map_mul i k.as k'.as, 1⟩
          hom_inv_id := SpHom.ext (_root_.mul_one 1), inv_hom_id := SpHom.ext (_root_.mul_one 1) }
      μIso_hom_natural_left _ _ := SpHom.ext rfl
      μIso_hom_natural_right _ _ := SpHom.ext rfl
      associativity _ _ _ := SpHom.ext rfl
      left_unitality _ := SpHom.ext (by
        change (1 : A) = 1 * (1 * 1)
        rw [_root_.mul_one, _root_.mul_one])
      right_unitality _ := SpHom.ext (by
        change (1 : A) = 1 * (1 * 1)
        rw [_root_.mul_one, _root_.mul_one]) }

/-- The multiplicative trivialisation of the split gerbe over any `i : K →* G`. -/
def splitTrivialization : (splitGerbe A G).Trivialization i where
  sect := spSect i
  sect_monoidal := (inferInstance : (spSect (A := A) i).Monoidal)
  proj_sect _ := rfl

end SplitGerbe

section ArcTrivialized

open AlgebraicGeometry

/-- Existence at an algebraically closed test ring: at `R = ℚ̄` (with `k = ℚ`, `G = 𝔾_m`), the
split `μ₂`-gerbe `LG(R) × Bμ₂(R)` with its trivial section over `L⁺G(R)` is an arc-trivialised
multiplicative gerbe.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem arcTrivializedGerbe_nonempty :
    Nonempty (LoopGroup.ArcTrivializedGerbe.{0, 0} ℚ (LaurentPolynomial ℚ) (AlgebraicClosure ℚ)) :=
  ⟨⟨splitGerbe _ _, splitTrivialization _⟩⟩

/-- Every object of an arc-trivialised gerbe has exactly two automorphisms: the band is
`μ₂(R) = {±1}`, of order `2` since `2 ≠ 0` in `R`.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
theorem arcTrivializedGerbe_card_aut (k : Type) [CommRing k] (H : Type) [CommRing H]
    [HopfAlgebra k H] (R : Type) [Field R] [IsSepClosed R] [NeZero (2 : R)] [Algebra k R]
    (P : LoopGroup.ArcTrivializedGerbe.{0, 0} k H R) (x : P.1.Tot) : Nat.card (Aut x) = 2 := by
  rw [multiplicativeGerbe_card_aut]
  refine (IsPrimitiveRoot.neg_one (ringChar R) fun h => ?_).card_rootsOfUnity
  exact NeZero.ne (2 : R) ((ringChar.spec R 2).mpr (h ▸ dvd_refl _))

end ArcTrivialized

section Pairing

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {Y₁ Y₂ T : C} [GrpObj Y₁]
  [GrpObj Y₂] [GrpObj T] (P : GrpObj.BilinearPairing Y₁ Y₂ T)

/-- Pairing with the unit gerbe is trivial: `⟨1, b⟩ = 1`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem bilinearPairing_one_left {W : C} (b : W ⟶ Y₂) : lift 1 b ≫ P.pair = 1 := by
  have h := P.mul_left 1 1 b
  rw [_root_.one_mul] at h
  exact left_eq_mul.mp h

/-- Characterisation: the fibre at a point `b` of the gerbe of a point `a` is `⟨a, b⟩`, on both sides.
Catalogue: rt-con-gm-gerbe-attached-point-commutative-group-prestack. -/
theorem comp_gerbeLeft (a : 𝟙_ C ⟶ Y₁) (b : 𝟙_ C ⟶ Y₂) :
    b ≫ P.gerbeLeft a = lift a b ≫ P.pair ∧ a ≫ P.gerbeRight b = lift a b ≫ P.pair := by
  constructor
  · rw [GrpObj.BilinearPairing.gerbeLeft, comp_lift_assoc, Category.comp_id, ← Category.assoc,
      toUnit_unique (b ≫ toUnit Y₂) (𝟙 _), Category.id_comp]
  · rw [GrpObj.BilinearPairing.gerbeRight, comp_lift_assoc, Category.comp_id, ← Category.assoc,
      toUnit_unique (a ≫ toUnit Y₁) (𝟙 _), Category.id_comp]

/-- The gerbe of a product of points is the product of the gerbes.
Catalogue: rt-con-gm-gerbe-attached-point-commutative-group-prestack. -/
theorem gerbeLeft_mul (a a' : 𝟙_ C ⟶ Y₁) :
    P.gerbeLeft (a * a') = P.gerbeLeft a * P.gerbeLeft a' := by
  rw [GrpObj.BilinearPairing.gerbeLeft, MonObj.comp_mul, P.mul_left]
  rfl

/-- `Γ^∨(1)` is twisted: `ℤ/2` has the sign character `ψ(1) = -1` with values in `μ₂(ℤ)`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem tateDual_sign : ∃ ψ : AddChar.TateDual (ZMod 2) ℤ, ψ 1 = -1 :=
  ⟨AddChar.zmodChar 2 (ζ := (-1 : ℤ)) (by rw [neg_one_sq]), by
    rw [AddChar.zmodChar_apply]; decide⟩

/-- Degenerate case: the Tate dual of the trivial group is trivial.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem tateDual_punit : Subsingleton (AddChar.TateDual PUnit ℤ) :=
  ⟨fun ψ χ => AddChar.ext _ _ fun x => by
    rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]⟩

/-- The group object of `Type` underlying a group. -/
abbrev grpObjOf (A : Type) [Group A] : GrpObj A :=
  (GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of A)).grp

/-- `Γ = ℤ/2`, written multiplicatively. -/
abbrev Γ₂ := Multiplicative (ZMod 2)

/-- `Γ^∨ = Hom(Γ, μ₂)`, `μ₂ = ℤˣ`. -/
abbrev Γ₂dual := Γ₂ →* ℤˣ

instance : GrpObj Γ₂ := grpObjOf Γ₂
instance : GrpObj Γ₂dual := grpObjOf Γ₂dual
instance : GrpObj ℤˣ := grpObjOf ℤˣ

/-- The evaluation pairing `Γ × Γ^∨ → ℤˣ`, `(g, χ) ↦ χ g`. -/
def evalPairing : GrpObj.BilinearPairing Γ₂ Γ₂dual ℤˣ where
  pair := TypeCat.ofHom fun p => p.2 p.1
  mul_left a a' b := by
    ext w
    exact congrArg Units.val (map_mul (b w) (a w) (a' w))
  mul_right a b b' := by
    ext w
    rfl

/-- The sign character `ℤ/2 → ℤˣ`. -/
def signChar : Γ₂dual where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- Existence: the evaluation pairing `ℤ/2 × Hom(ℤ/2, μ₂) → μ₂` is a bilinear pairing, and it is
nondegenerate on both sides (on generalised elements); `⟨t, sign⟩ = -1`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem evalPairing_nondegenerate :
    evalPairing.pair (Multiplicative.ofAdd 1, signChar) = -1 ∧
    (∀ {W : Type} (a : W ⟶ Γ₂), lift (fst W Γ₂dual ≫ a) (snd W Γ₂dual) ≫ evalPairing.pair = 1 →
      a = 1) ∧
    ∀ {W : Type} (b : W ⟶ Γ₂dual), lift (snd W Γ₂) (fst W Γ₂ ≫ b) ≫ evalPairing.pair = 1 →
      b = 1 := by
  refine ⟨rfl, fun {W} a h => ?_, fun {W} b h => ?_⟩
  · ext w
    have hw := congrArg (fun f => f (w, signChar)) h
    change signChar (a w) = 1 at hw
    change a w = 1
    revert hw
    generalize a w = x
    revert x
    decide
  · ext w x
    have hw := congrArg (fun f => f (w, x)) h
    exact congrArg Units.val hw

/-- The evaluation pairing sends the point `t` of `ℤ/2` to evaluation at `t`, which is not trivial, and
a character, as a point of the dual, to itself.
Catalogue: rt-con-gm-gerbe-attached-point-commutative-group-prestack. -/
theorem evalPairing_gerbe (χ : Γ₂dual) :
    evalPairing.gerbeLeft (TypeCat.ofHom fun _ => Multiplicative.ofAdd 1) signChar = -1 ∧
      ∀ g, evalPairing.gerbeRight (TypeCat.ofHom fun _ => χ) g = χ g :=
  ⟨rfl, fun _ => rfl⟩

/-- Exclusion: multiplication `ℤˣ × ℤˣ → ℤˣ` is not bilinear (at `b = -1`,
`⟨(-1)(-1), -1⟩ = -1` but `⟨-1, -1⟩² = 1`).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem bilinearPairing_not_mul (P : GrpObj.BilinearPairing ℤˣ ℤˣ ℤˣ) :
    P.pair ≠ TypeCat.ofHom fun p => p.1 * p.2 := by
  intro hP
  have h := congrArg (fun f => f PUnit.unit)
    (P.mul_left (W := PUnit) (TypeCat.ofHom fun _ => -1) (TypeCat.ofHom fun _ => -1)
      (TypeCat.ofHom fun _ => -1))
  simp only [hP] at h
  exact absurd h (by decide)

/-- Exclusion: a nondegenerate gerbe pairing is never the trivial pairing once `Ge_{Γ^∨(1)}(X)`
has a nontrivial generalised point.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem verdierGerbePairing_ne_one {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {Ge : AddCommGrpCat.{u} ⥤ Grp C} {T : Grp C} {Γ k : Type u} [AddCommGroup Γ] [Finite Γ]
    [CommRing k] (P : NondegenerateGerbePairing Ge T Γ k) {W : C}
    (b : W ⟶ (Ge.obj (.of (AddChar.TateDual Γ k))).X) (hb : b ≠ 1) : P.pair ≠ 1 := by
  intro h
  exact hb (P.nondegenerate_right b (by rw [h, Hom.one_def, Hom.one_def, ← Category.assoc,
    toUnit_unique (_ ≫ toUnit _) (toUnit _)]))

/-- `A ↦ A`, as the group object `Multiplicative A` of `Type` (the gerbes `Ge_A(X)` read
on points, `X = pt`, 1-truncated).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev pointGe : AddCommGrpCat.{0} ⥤ Grp (Type) :=
  AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat ⋙ GrpTypeEquivalenceGrp.inverse

/-- `𝔾_m(ℤ) = ℤˣ` as a group object of `Type`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev unitsGrp : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of ℤˣ)

/-- The value `ψ(g) ∈ ℤˣ` of an additive character.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def charUnit (g : ZMod 2) (ψ : AddChar.TateDual (ZMod 2) ℤ) : ℤˣ :=
  ⟨ψ g, ψ (-g), by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

/-- The sign character `ψ(1) = -1` of `ℤ/2`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def signAddChar : AddChar.TateDual (ZMod 2) ℤ :=
  AddChar.zmodChar 2 (ζ := (-1 : ℤ)) (by rw [neg_one_sq])

/-- The sign character separates the points of `ℤ/2`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem signAddChar_separates : ∀ x : ZMod 2, signAddChar x = 1 → x = 0 := by
  decide

/-- Degenerate witness (a), not a model: the evaluation pairing `Γ × Γ^∨(1) → 𝔾_m`,
`(g, ψ) ↦ ψ(g)`, for `Γ = ℤ/2`, `k = ℤ`, in the dimension-zero shadow `X = pt`, `Ge_A = A` (a
discrete group object of `Type`, 0-truncated, not `B²` of anything). It is bilinear and
nondegenerate on both sides (the sign character separates `ℤ/2`; characters are functions), but
it is not the source's pairing of gerbe stacks on a curve.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def evalVerdierPairing : NondegenerateGerbePairing pointGe unitsGrp (ZMod 2) ℤ where
  pair := TypeCat.ofHom fun p => charUnit (Multiplicative.toAdd p.1) p.2
  mul_left a a' b := by
    ext w
    exact Units.ext (AddChar.map_add_eq_mul (b w) _ _)
  mul_right a b b' := by
    ext w
    exact Units.ext rfl
  nondegenerate_left {W} a h := by
    ext w
    have hw := congrArg (fun f => f (w, signAddChar)) h
    change charUnit (Multiplicative.toAdd (a w)) signAddChar = 1 at hw
    replace hw := congrArg Units.val hw
    change signAddChar (Multiplicative.toAdd (a w)) = 1 at hw
    change Multiplicative.ofAdd (Multiplicative.toAdd (a w)) = Multiplicative.ofAdd (0 : ZMod 2)
    exact congrArg Multiplicative.ofAdd (signAddChar_separates _ hw)
  nondegenerate_right {W} b h := by
    ext w
    refine AddChar.ext _ _ fun x => ?_
    exact congrArg Units.val (congrArg (fun f => f (w, Multiplicative.ofAdd x)) h)

/-- The cohomology `H⁰ ⊕ H¹ ⊕ H² = A × (A × A) × A` of a genus-one curve `E` over an
algebraically closed field with coefficients `A` (`H¹(E, A) = Hom(π₁(E), A) = A²` for `|A|` prime
to the characteristic, `H²(E, A) = A` by the fundamental class), functorial in `A`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def genusOneCoh : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := .of (A × (A × A) × A)
  map f := AddCommGrpCat.ofHom (f.hom.prodMap ((f.hom.prodMap f.hom).prodMap f.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Ge_A(E)` read on homotopy groups, `π₂ ⊕ π₁ ⊕ π₀ = H⁰ ⊕ H¹ ⊕ H²` of
`B²(C·(E, A))`, as a group object of `Type`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev genusOneGe : AddCommGrpCat.{0} ⥤ Grp (Type) := genusOneCoh ⋙ pointGe

/-- The algebraically closed field `k = \bar ℚ`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- `𝔾_m(\bar ℚ)` as a group object of `Type`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev qbarUnitsGrp : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of Qbarˣ)

/-- The value `ψ(g) ∈ kˣ` of an additive character of any abelian group.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def charVal {Γ k : Type*} [AddCommGroup Γ] [CommRing k] (ψ : AddChar Γ k) (g : Γ) : kˣ :=
  ⟨ψ g, ψ (-g), by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

/-- The cup product `H*(E, Γ) × H*(E, Γ^∨(1)) → H²(E, μ_∞) = μ_∞ ⊆ kˣ` of a genus-one
curve: `H⁰ × H²`, `H²× H⁰` by evaluation and `H¹ × H¹` by the alternating form
`(x₁, x₂) ∪ (ψ₁, ψ₂) = ψ₂(x₁) ψ₁(x₂)⁻¹`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def cupVal {Γ k : Type*} [AddCommGroup Γ] [CommRing k] (x : Γ × (Γ × Γ) × Γ)
    (ψ : AddChar Γ k × (AddChar Γ k × AddChar Γ k) × AddChar Γ k) : kˣ :=
  charVal ψ.2.2 x.1 * charVal ψ.1 x.2.2 * charVal ψ.2.1.2 x.2.1.1 * (charVal ψ.2.1.1 x.2.1.2)⁻¹

/-- The sign character `ψ(1) = -1` of `ℤ/2` over `\bar ℚ`, a generator of
`Γ^∨(1) = μ₂(\bar ℚ)`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def qbarSign : AddChar.TateDual (ZMod 2) Qbar :=
  AddChar.zmodChar 2 (ζ := (-1 : Qbar)) (by rw [neg_one_sq])

/-- The sign character over `\bar ℚ` separates the points of `ℤ/2` (`-1 ≠ 1`).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem qbarSign_separates (x : ZMod 2) (h : qbarSign x = 1) : x = 0 := by
  fin_cases x
  · rfl
  · exfalso
    change ((-1 : Qbar) ^ (1 : ZMod 2).val) = 1 at h
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one] at h
    norm_num at h

section CupLemmas

variable {Γ k : Type*} [AddCommGroup Γ] [CommRing k]

/-- `ψ(g + g') = ψ(g) ψ(g')` in `kˣ`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem charVal_add (ψ : AddChar Γ k) (g g' : Γ) :
    charVal ψ (g + g') = charVal ψ g * charVal ψ g' :=
  Units.ext (AddChar.map_add_eq_mul ψ g g')

/-- `ψ(0) = 1` in `kˣ`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem charVal_zero (ψ : AddChar Γ k) : charVal ψ 0 = 1 :=
  Units.ext (AddChar.map_zero_eq_one ψ)

/-- `(ψ + φ)(g) = ψ(g) φ(g)` in `kˣ` (the group law of `Γ^∨(1)`).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem charVal_add_char (ψ φ : AddChar Γ k) (g : Γ) :
    charVal (ψ + φ) g = charVal ψ g * charVal φ g :=
  Units.ext rfl

/-- The trivial character takes the value `1`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem charVal_zero_char (g : Γ) : charVal (0 : AddChar Γ k) g = 1 :=
  Units.ext rfl

/-- The cup product is multiplicative in the first variable.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem cupVal_add_left (x x' : Γ × (Γ × Γ) × Γ)
    (ψ : AddChar Γ k × (AddChar Γ k × AddChar Γ k) × AddChar Γ k) :
    cupVal (x + x') ψ = cupVal x ψ * cupVal x' ψ := by
  simp only [cupVal, Prod.fst_add, Prod.snd_add, charVal_add, mul_inv]
  ac_rfl

/-- The cup product is multiplicative in the second variable.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem cupVal_add_right (x : Γ × (Γ × Γ) × Γ)
    (ψ ψ' : AddChar Γ k × (AddChar Γ k × AddChar Γ k) × AddChar Γ k) :
    cupVal x (ψ + ψ') = cupVal x ψ * cupVal x ψ' := by
  simp only [cupVal, Prod.fst_add, Prod.snd_add, charVal_add_char, mul_inv]
  ac_rfl

/-- A class of `H*(E, Γ^∨(1))` pairing trivially with all of `H*(E, Γ)` is `0`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem cupVal_eq_one_right (ψ : AddChar Γ k × (AddChar Γ k × AddChar Γ k) × AddChar Γ k)
    (h : ∀ x, cupVal x ψ = 1) : ψ = 0 := by
  have key : ∀ (χ : AddChar Γ k), (∀ g, charVal χ g = 1) → χ = 0 := fun χ hχ =>
    AddChar.ext _ _ fun g => congrArg Units.val (hχ g)
  obtain ⟨ψ₀, ⟨ψ₁, ψ₂⟩, ψ₃⟩ := ψ
  refine Prod.ext (key _ fun g => ?_) (Prod.ext (Prod.ext (key _ fun g => ?_)
    (key _ fun g => ?_)) (key _ fun g => ?_))
  · simpa only [cupVal, charVal_zero, _root_.one_mul, _root_.mul_one, inv_one] using
      h (0, (0, 0), g)
  · simpa only [cupVal, charVal_zero, _root_.mul_one, _root_.one_mul, inv_eq_one] using
      h (0, (0, g), 0)
  · simpa only [cupVal, charVal_zero, _root_.mul_one, _root_.one_mul, inv_one] using
      h (0, (g, 0), 0)
  · simpa only [cupVal, charVal_zero, _root_.mul_one, inv_one] using h (g, (0, 0), 0)

end CupLemmas

/-- A class of `H*(E, ℤ/2)` pairing trivially with all of `H*(E, μ₂(\bar ℚ))` is `0`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem cupVal_eq_one_left (x : ZMod 2 × (ZMod 2 × ZMod 2) × ZMod 2)
    (h : ∀ ψ : AddChar (ZMod 2) Qbar × (AddChar (ZMod 2) Qbar × AddChar (ZMod 2) Qbar) ×
      AddChar (ZMod 2) Qbar, cupVal x ψ = 1) : x = 0 := by
  have key : ∀ g : ZMod 2, charVal qbarSign g = 1 → g = 0 := fun g hg =>
    qbarSign_separates g (congrArg Units.val hg)
  obtain ⟨x₀, ⟨x₁, x₂⟩, x₃⟩ := x
  refine Prod.ext (key _ ?_) (Prod.ext (Prod.ext (key _ ?_) (key _ ?_)) (key _ ?_))
  · simpa only [cupVal, charVal_zero_char, _root_.mul_one, inv_one] using
      h (0, (0, 0), qbarSign)
  · simpa only [cupVal, charVal_zero_char, _root_.mul_one, _root_.one_mul, inv_one] using
      h (0, (0, qbarSign), 0)
  · simpa only [cupVal, charVal_zero_char, _root_.mul_one, _root_.one_mul, inv_eq_one] using
      h (0, (qbarSign, 0), 0)
  · simpa only [cupVal, charVal_zero_char, _root_.one_mul, _root_.mul_one, inv_one] using
      h (qbarSign, (0, 0), 0)

/-- Degenerate (0-truncated) witness, not a model: the cup-product (Poincaré–Verdier) pairing of a
genus-one curve `E` (an elliptic curve over `\bar ℚ`) at `Γ = ℤ/2`, `k = \bar ℚ`,
`T = 𝔾_m(\bar ℚ)`: `H*(E, Γ) × H*(E, Γ^∨(1)) → H²(E, μ₂) = μ₂ ⊆ 𝔾_m`, with `H⁰ × H²` and
`H² × H⁰` by evaluation and `H¹ × H¹` a chosen alternating form. It is a decategorified shadow of
(8.12) (the source's characterisation: on `π₀` the cup product `H² × H⁰ ⊕ H¹ × H¹ ⊕ H⁰ × H²`):
`Ge_A(E)` is read through `π_*` (`genusOneGe`) as a discrete group object of `Type`, not the gerbe
stack `B²(C·(E, A))`; `E` enters only through this docstring, and the graded pairings
`π_i × π_j → π_{i+j}` are lumped into one. Bilinear, and nondegenerate on both sides (perfectness
is not proved, and the structure does not express it); it takes the value `-1` on the fundamental
class pairing (`genusOneCupPairing_fundamental`).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
def genusOneCupPairing :
    NondegenerateGerbePairing genusOneGe qbarUnitsGrp (ZMod 2) Qbar where
  pair := TypeCat.ofHom fun p => cupVal (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)
  mul_left a a' b := by
    ext w
    exact cupVal_add_left _ _ _
  mul_right a b b' := by
    ext w
    exact cupVal_add_right _ _ _
  nondegenerate_left {W} a h := by
    ext w
    exact congrArg Multiplicative.ofAdd (cupVal_eq_one_left _ fun ψ =>
      congrArg (fun f => f (w, Multiplicative.ofAdd ψ)) h)
  nondegenerate_right {W} b h := by
    ext w
    exact congrArg Multiplicative.ofAdd (cupVal_eq_one_right _ fun x =>
      congrArg (fun f => f (w, Multiplicative.ofAdd x)) h)

/-- The cup pairing is not trivial: the generator `1 ∈ H⁰(E, ℤ/2)` against the sign character
in `H²(E, μ₂)` gives `-1`.
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
theorem genusOneCupPairing_fundamental :
    cupVal (k := Qbar) ((1 : ZMod 2), ((0 : ZMod 2), (0 : ZMod 2)), (0 : ZMod 2))
      (0, (0, 0), qbarSign) = -1 := by
  apply Units.ext
  change qbarSign 1 * 1 * 1 * 1 = -1
  rw [qbarSign, AddChar.zmodChar_apply, show (1 : ZMod 2).val = 1 from rfl]
  simp only [pow_one, _root_.mul_one]

end Pairing

section CatRep

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮]

/-- A 1-morphism intertwines the actions: `F(a ⊙ x) ≅ a ⊙ F(x)`.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_hom_linear {M N : CategoricalRepresentation.{u, v} 𝒮}
    (F : M.Hom N) (a : 𝒮) (x : M.carrier) :
    Nonempty (F.functor.obj (a ⊙ₗ x) ≅ a ⊙ₗ F.functor.obj x) :=
  ⟨(Functor.LeftLinear.μₗIso F.functor a x).symm⟩

/-- Every categorical representation is unital, and `𝒮` (convolution) is one (the regular one).
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_unital (𝒮 : Type u) [Category.{v} 𝒮] [MonoidalCategory 𝒮] :
    (∀ (M : CategoricalRepresentation.{u, v} 𝒮) (x : M.carrier), Nonempty (𝟙_ 𝒮 ⊙ₗ x ≅ x)) ∧
      Nonempty (CategoricalRepresentation.{u, v} 𝒮) :=
  ⟨fun _ x => ⟨λₗ x⟩, ⟨{ carrier := 𝒮 }⟩⟩

/-- The characters `ℤ` of `𝔾_m` as a discrete monoidal category. -/
abbrev Chars := Discrete (Multiplicative ℤ)

/-- The regular categorical representation of `Chars`. -/
abbrev regularRep : CategoricalRepresentation.{0, 0} Chars := { carrier := Chars }

/-- Exclusion: on the regular representation of the characters `ℤ`, a constant functor is not
`𝒮`-linear (`t ⊙ c ≠ c`).
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_const_not_hom (c : Chars) :
    ¬ ∃ F : regularRep.Hom regularRep, F.functor = (Functor.const Chars).obj c := by
  rintro ⟨F, hF⟩
  have h := Discrete.eq_of_hom (@Functor.LaxLeftLinear.μₗ _ _ _ _ _ _ _ _ _ _
    F.linear.toLaxLeftLinear (⟨Multiplicative.ofAdd 1⟩ : Chars) c)
  rw [hF] at h
  exact absurd (mul_eq_right.mp h) (by decide)

/-- Right translation `x ↦ x g` on `Chars`. -/
def rightTranslate (g : Multiplicative ℤ) : Chars ⥤ Chars := Discrete.functor fun x => ⟨x * g⟩

/-- Right translation is `𝒮`-linear (`a (x g) = (a x) g`). -/
instance (g : Multiplicative ℤ) : (rightTranslate g).LeftLinear Chars where
  μₗ _ _ := Discrete.eqToHom (_root_.mul_assoc _ _ _).symm
  μₗ_naturality_left _ _ := Subsingleton.elim _ _
  μₗ_naturality_right _ _ _ _ := Subsingleton.elim _ _
  μₗ_associativity _ _ _ := Subsingleton.elim _ _
  μₗ_unitality _ := Subsingleton.elim _ _
  δₗ _ _ := Discrete.eqToHom (_root_.mul_assoc _ _ _)
  δₗ_naturality_left _ _ := Subsingleton.elim _ _
  δₗ_naturality_right _ _ _ _ := Subsingleton.elim _ _
  δₗ_associativity _ _ _ := Subsingleton.elim _ _
  δₗ_unitality_inv _ := Subsingleton.elim _ _
  μₗ_comp_δₗ _ _ := Subsingleton.elim _ _
  δₗ_comp_μₗ _ _ := Subsingleton.elim _ _

/-- Right translation by `g` as a 1-morphism `regularRep ⟶ regularRep`. -/
def rightTranslateHom (g : Multiplicative ℤ) : regularRep ⟶ regularRep :=
  (⟨rightTranslate g⟩ : regularRep.Hom regularRep)

/-- Inhabitant: right translation `x ↦ x t` by the generator `t = 1 ∈ ℤ` of the characters, an
`𝒮`-linear endofunctor of the regular categorical representation (not the identity: it moves
every object, `translateOneHom_obj`).
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def translateOneHom : regularRep.Hom regularRep := ⟨rightTranslate (.ofAdd 1)⟩

/-- `translateOneHom` sends the character `0` to `1`.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem translateOneHom_obj :
    translateOneHom.functor.obj (⟨1⟩ : Chars) = ⟨.ofAdd 1⟩ :=
  Discrete.ext (_root_.one_mul _)

/-- Composition of 1-morphisms composes the functors: translating by `1` twice translates by `2`,
and the identity fixes objects.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_comp_translate :
    (CategoricalRepresentation.Hom.functor
        (rightTranslateHom (.ofAdd 1) ≫ rightTranslateHom (.ofAdd 1))).obj (⟨1⟩ : Chars) =
      ⟨.ofAdd 2⟩ ∧
    (CategoricalRepresentation.Hom.functor (𝟙 regularRep)).obj (⟨1⟩ : Chars) = ⟨1⟩ :=
  ⟨Discrete.ext (by decide), rfl⟩

open CategoricalRepresentation Functor.LaxLeftLinear in
/-- A natural isomorphism whose `hom` is compatible with the lineators is an isomorphism of
1-morphisms (a 2-isomorphism); its inverse is then compatible too. -/
def hom₂IsoMk {M N : CategoricalRepresentation.{u, v} 𝒮} {F G : M.Hom N}
    (e : F.functor ≅ G.functor)
    (h : ∀ (a : 𝒮) (x : M.carrier),
      a ⊴ₗ e.hom.app x ≫ μₗ G.functor a x = μₗ F.functor a x ≫ e.hom.app (a ⊙ₗ x)) :
    F ≅ G where
  hom := Hom₂.mk e.hom h
  inv := Hom₂.mk e.inv fun a x => by
    calc a ⊴ₗ e.inv.app x ≫ μₗ F.functor a x
        = a ⊴ₗ e.inv.app x ≫ (μₗ F.functor a x ≫ e.hom.app (a ⊙ₗ x)) ≫ e.inv.app (a ⊙ₗ x) := by
          rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      _ = (a ⊴ₗ e.inv.app x ≫ a ⊴ₗ e.hom.app x) ≫ μₗ G.functor a x ≫ e.inv.app (a ⊙ₗ x) := by
          rw [← h, Category.assoc, Category.assoc]
      _ = μₗ G.functor a x ≫ e.inv.app (a ⊙ₗ x) := by
          rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_app,
            MonoidalLeftAction.actionHomRight_id, Category.id_comp]
  hom_inv_id := Hom₂.ext e.hom_inv_id
  inv_hom_id := Hom₂.ext e.inv_hom_id

open CategoricalRepresentation Functor.LaxLeftLinear in
/-- An `𝒮`-linear equivalence (an equivalence of carriers whose functors are `𝒮`-linear and whose
unit and counit are compatible with the lineators) is an equivalence in the bicategory of
categorical representations, with 1-morphisms `e.functor` and `e.inverse`.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_equivalence_of_linear
    {M N : CategoricalRepresentation.{u, v} 𝒮} (e : M.carrier ≌ N.carrier)
    [e.functor.LeftLinear 𝒮] [e.inverse.LeftLinear 𝒮]
    (hu : ∀ (a : 𝒮) (x : M.carrier), a ⊴ₗ e.unit.app x ≫ μₗ e.inverse a (e.functor.obj x) ≫
      e.inverse.map (μₗ e.functor a x) = e.unit.app (a ⊙ₗ x))
    (hc : ∀ (a : 𝒮) (y : N.carrier), a ⊴ₗ e.counit.app y =
      (μₗ e.functor a (e.inverse.obj y) ≫ e.functor.map (μₗ e.inverse a y)) ≫
        e.counit.app (a ⊙ₗ y)) :
    ∃ E : Bicategory.Equivalence M N,
      Hom.functor E.hom = e.functor ∧ Hom.functor E.inv = e.inverse := by
  let F : M.Hom N := ⟨e.functor⟩
  let G : N.Hom M := ⟨e.inverse⟩
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := F) (g := G)
    (hom₂IsoMk (F := Hom.id M) (G := F.comp G) e.unitIso fun a x => ?_)
    (hom₂IsoMk (F := G.comp F) (G := Hom.id N) e.counitIso fun a y => ?_), rfl, rfl⟩
  · change a ⊴ₗ e.unit.app x ≫ μₗ e.inverse a (e.functor.obj x) ≫
        e.inverse.map (μₗ e.functor a x) = 𝟙 _ ≫ e.unit.app (a ⊙ₗ x)
    rw [Category.id_comp, hu]
  · change a ⊴ₗ e.counit.app y ≫ 𝟙 _ =
      (μₗ e.functor a (e.inverse.obj y) ≫ e.functor.map (μₗ e.inverse a y)) ≫
        e.counit.app (a ⊙ₗ y)
    rw [Category.comp_id, hc]

open CategoricalRepresentation Functor.LaxLeftLinear in
/-- An equivalence in the bicategory of categorical representations is, after forgetting the
lineators, an equivalence of the carrier categories.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem categoricalRepresentation_equivalence_carrier
    {M N : CategoricalRepresentation.{u, v} 𝒮} (E : Bicategory.Equivalence M N) :
    Nonempty (M.carrier ≌ N.carrier) :=
  ⟨CategoryTheory.Equivalence.mk (Hom.functor E.hom) (Hom.functor E.inv)
    { hom := Hom₂.nat E.unit.hom
      inv := Hom₂.nat E.unit.inv
      hom_inv_id := congrArg Hom₂.nat E.unit.hom_inv_id
      inv_hom_id := congrArg Hom₂.nat E.unit.inv_hom_id }
    { hom := Hom₂.nat E.counit.hom
      inv := Hom₂.nat E.counit.inv
      hom_inv_id := congrArg Hom₂.nat E.counit.hom_inv_id
      inv_hom_id := congrArg Hom₂.nat E.counit.inv_hom_id }⟩

end CatRep

section Hom₂Model

variable {𝒮 : Type u} [Category.{v} 𝒮] [MonoidalCategory 𝒮]

/-- The regular categorical representation of `𝒮`, acting on itself by `⊗`. -/
abbrev selfRep (𝒮 : Type u) [Category.{v} 𝒮] [MonoidalCategory 𝒮] :
    CategoricalRepresentation.{u, v} 𝒮 := { carrier := 𝒮 }

/-- Right tensoring `x ↦ x ⊗ c` is `𝒮`-linear, with lineator the associator. -/
instance tensorRightLeftLinear (c : 𝒮) : (tensorRight c).LeftLinear 𝒮 where
  μₗ a x := (α_ a x c).inv
  δₗ a x := (α_ a x c).hom
  μₗ_naturality_left f x := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionHomLeft, whiskerRight_tensor, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Functor.flip_obj_map, curriedTensor_map_app]
  μₗ_naturality_right a x y f := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      Functor.flip_obj_map, curriedTensor_map_app, selfLeftAction_actionHomRight, whisker_assoc,
      Iso.inv_hom_id_assoc]
  μₗ_associativity a b x := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionAssocIso, Functor.flip_obj_map, curriedTensor_map_app,
      selfLeftAction_actionHomRight, pentagon_hom_inv_inv_inv_hom]
  μₗ_unitality x := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app,
      leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]
  δₗ_naturality_left f x := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionHomLeft, Functor.flip_obj_map, curriedTensor_map_app,
      whiskerRight_tensor, Iso.hom_inv_id_assoc]
  δₗ_naturality_right a x y f := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionHomRight, Functor.flip_obj_map, curriedTensor_map_app, whisker_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_associativity a b x := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionAssocIso, Functor.flip_obj_map, curriedTensor_map_app,
      selfLeftAction_actionHomRight, pentagon]
  δₗ_unitality_inv x := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app,
      leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  μₗ_comp_δₗ a x := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      Iso.inv_hom_id]
  δₗ_comp_μₗ a x := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      Iso.hom_inv_id]

/-- Right tensoring by `c` as a 1-morphism of the regular representation. -/
def tensorRightHom (c : 𝒮) : (selfRep 𝒮).Hom (selfRep 𝒮) := ⟨tensorRight c⟩

/-- A morphism `f : c ⟶ c'` gives the 2-morphism `x ◁ f` between right tensorings. -/
def tensorRightHom₂ {c c' : 𝒮} (f : c ⟶ c') :
    CategoricalRepresentation.Hom₂ (tensorRightHom c) (tensorRightHom c') where
  nat := (tensoringRight 𝒮).map f
  comm a x := by
    change a ◁ x ◁ f ≫ (α_ a x c').inv = (α_ a x c).inv ≫ (a ⊗ x) ◁ f
    simp only [tensor_whiskerLeft, Iso.inv_hom_id_assoc]

end Hom₂Model

/-- Negation on `Bool`, as a morphism of `Type`. -/
def boolNot : Bool ⟶ Bool := TypeCat.ofHom not

/-- Inhabitant: in the regular categorical representation of `𝒮 = Type` (acting on itself by
`×`), the 2-endomorphism `x × Bool ⟶ x × Bool`, `(x, b) ↦ (x, ¬b)`, of the `𝒮`-linear functor
`- × Bool` (lineator the associator); not the identity (`notHom₂_ne_id`).
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def notHom₂ : CategoricalRepresentation.Hom₂ (tensorRightHom (Bool : Type))
    (tensorRightHom (Bool : Type)) := tensorRightHom₂ boolNot

/-- `notHom₂` is not the identity 2-morphism: it flips `(⋆, true)` to `(⋆, false)`.
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
theorem notHom₂_ne_id : notHom₂ ≠ CategoricalRepresentation.Hom₂.id _ := by
  intro h
  have h₁ : notHom₂.nat.app PUnit (PUnit.unit, true) = (PUnit.unit, false) := rfl
  have h₂ : (CategoricalRepresentation.Hom₂.id (tensorRightHom (Bool : Type))).nat.app PUnit
      (PUnit.unit, true) = (PUnit.unit, true) := rfl
  rw [h, h₂] at h₁
  exact absurd (congrArg Prod.snd h₁) (by decide)

end LocalHeckeGerbeSanity
