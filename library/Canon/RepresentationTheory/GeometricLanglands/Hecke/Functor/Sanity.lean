import Canon.RepresentationTheory.GeometricLanglands.Hecke.Functor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

noncomputable section

namespace HeckeFunctorSanity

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

/-- The function-level model of a sheaf formalism on `Type`. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The skyscraper `δ_a` in degree `0`. -/
def delta {X : Type} [DecidableEq X] (a : X) : model.D X :=
  (⟨(1, fun x => if x = a then 1 else 0)⟩ : Discrete _)

/-- Translation by `1` on `ℤ/3`, in the role of `^LTrans_{μ,x̃}`. -/
def shift3 : Fin 3 ≅ Fin 3 := (Equiv.addRight (1 : Fin 3)).toIso

/-- The abelianized Hecke functor of a translation pushes skyscrapers forward:
`^L_ab H(δ₀) = δ₁` for translation by `1` on `ℤ/3`.
Catalogue: rt-con-hecke-modification-2. -/
theorem abelianizedHeckeFunctor_delta_zero :
    (model.abelianizedHeckeFunctor shift3).obj (delta 0) = delta 1 := by
  refine Discrete.ext (Prod.ext (mul_one (1 : Multiplicative ℤ)) (funext fun y => ?_))
  show ∑ᶠ x ∈ {x : Fin 3 | x + 1 = y}, (if x = 0 then (1 : ℚ) else 0) * 1 =
    if y = 1 then 1 else 0
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  fin_cases y <;> simp +decide

/-- The abelianized Hecke functor of a translation preserves the structure sheaf, `^L_ab H(O) = O`.
Catalogue: rt-con-hecke-modification-2. -/
theorem abelianizedHeckeFunctor_unit :
    (model.abelianizedHeckeFunctor shift3).obj (𝟙_ _) = 𝟙_ _ := by
  refine Discrete.ext (Prod.ext (mul_one (1 : Multiplicative ℤ)) (funext fun y => ?_))
  show ∑ᶠ x ∈ {x : Fin 3 | x + 1 = y}, (1 : ℚ) * 1 = 1
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fin.sum_univ_three]
  fin_cases y <;> simp +decide

/-- The abelianized Hecke correspondence is the graph of `^LTrans`: `q(z) = p(z) + 1` for
translation by `1` on `ℤ/3`.
Catalogue: rt-con-hecke-modification-2. -/
theorem abelianizedHeckeCorrespondence_graph (z : Fin 3) :
    @id (Fin 3) ((ShriekSheafFormalism.abelianizedHeckeCorrespondence shift3).map
      WalkingSpan.Hom.snd z) = @id (Fin 3)
        ((ShriekSheafFormalism.abelianizedHeckeCorrespondence shift3).map
          WalkingSpan.Hom.fst z) + 1 :=
  rfl

section GlobalKernel

universe w

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {Bun Xo : Type u}
  {Hc : HeckeCorrespondence k H Bun Xo} {E LG : Type u} [Field E] [Group LG]
  {F : ShriekSheafFormalism.{w} (Type u)} {perv : ObjectProperty (F.D (AffineGrassmannian k H k))}
  {S : FDRep E LG ⥤ (perv ⊓ F.IsEquivariant (AffineGrassmannian.arcAction k H)).FullSubcategory}

/-- The source's condition on `F_V^glob`: on each fibre `Gr_x^{P'}` of `h→` it restricts to the
Satake sheaf `S(V)`, naturally in `V`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem nonempty_kernel_fiber (K : Hc.GlobalKernel F S) (b : Xo × Bun) :
    Nonempty (K.kernel ⋙
        F.pull (TypeCat.ofHom (Subtype.val : {z // Hc.hRight z = b} → Hc.hecke)) ≅
      S ⋙ ObjectProperty.ι _ ⋙ F.pull (TypeCat.ofHom (Hc.fiberGr b))) := by
  have h : TypeCat.ofHom (Subtype.val : {z // Hc.hRight z = b} → Hc.hecke) ≫ Hc.position =
      TypeCat.ofHom (Hc.fiberGr b) := by
    ext ⟨z, rfl⟩
    rfl
  exact ⟨Functor.isoWhiskerRight K.iso _ ≪≫ Functor.isoWhiskerLeft (S ⋙ ObjectProperty.ι _)
    ((F.pullComp _ _).symm ≪≫ eqToIso (by rw [h]))⟩

/-- The Satake functor determines the Hecke functors: any two global kernels for it give isomorphic
functors `H_V`, for every `V`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem nonempty_heckeFunctor_iso (K K' : Hc.GlobalKernel F S) (V : FDRep E LG) :
    Nonempty (K.heckeFunctor V ≅ K'.heckeFunctor V) :=
  ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    ((curriedTensor _).flip.mapIso ((K.iso ≪≫ K'.iso.symm).app V)) _)⟩

/-- Every Satake functor has a global kernel.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem nonempty_globalKernel : Nonempty (Hc.GlobalKernel F S) :=
  ⟨⟨_, Iso.refl _⟩⟩

/-- The same correspondence, with the trivialisation of `P'` on the disc `D_x` changed by
`a b ∈ G(O)` at `b = (x, P')`. -/
def retrivialise (Hc : HeckeCorrespondence k H Bun Xo) (a : Xo × Bun → ArcGroup k H k) :
    HeckeCorrespondence k H Bun Xo where
  hecke := Hc.hecke
  hLeft := Hc.hLeft
  hRight := Hc.hRight
  fiberGr b := (Hc.fiberGr b).trans (MulAction.toPerm (ArcGroup.toLoopGroup k H k (a b)))

/-- The sheaf `F_V^glob` does not depend on the trivialisations of the `P'` on the discs `D_x`, as
`S(V)` is `G(O)`-equivariant.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem nonempty_kernel_retrivialise (a : Xo × Bun → ArcGroup k H k) (K : Hc.GlobalKernel F S)
    (K' : (retrivialise Hc a).GlobalKernel F S) (V : FDRep E LG) :
    Nonempty (K.kernel.obj V ≅ K'.kernel.obj V) := by
  obtain ⟨e⟩ := (S.obj V).property.2
  let g : Hc.hecke ⟶ ArcGroup k H k ⊗ AffineGrassmannian k H k :=
    CartesianMonoidalCategory.lift (TypeCat.ofHom fun z => a (Hc.hRight z)) Hc.position
  have h1 : g ≫ CartesianMonoidalCategory.snd _ _ = Hc.position :=
    CartesianMonoidalCategory.lift_snd _ _
  have h2 : g ≫ AffineGrassmannian.arcAction k H = (retrivialise Hc a).position := rfl
  exact ⟨K.iso.app V ≪≫ (eqToIso (by rw [h1]; rfl) ≪≫ (F.pullComp g _).app _ ≪≫
    (F.pull g).mapIso e.symm ≪≫ ((F.pullComp g _).app _).symm ≪≫ eqToIso (by rw [h2]; rfl)) ≪≫
      (K'.iso.app V).symm⟩

end GlobalKernel

/-- For the trivial group `G(R((t)))` has one point. -/
instance : Subsingleton (WithConv (ℚ →ₐ[ℚ] LaurentSeries ℚ)) :=
  ⟨fun a b => by cases a; cases b; congr 1; exact Subsingleton.elim _ _⟩

/-- For the trivial group the loop group is trivial. -/
instance : Subsingleton (LoopGroup ℚ ℚ ℚ) := ⟨fun _ _ => Units.ext (Subsingleton.elim _ _)⟩

/-- For the trivial group `Gr_G` is a point. -/
instance : Subsingleton (AffineGrassmannian ℚ ℚ ℚ) :=
  (QuotientGroup.mk_surjective (s := (ArcGroup.toLoopGroup ℚ ℚ ℚ).range)).subsingleton

/-- The base point of `Gr_G`. -/
def grPt : AffineGrassmannian ℚ ℚ ℚ := QuotientGroup.mk 1

/-- The Hecke correspondence of the trivial group, `Hecke = X° × Bun`, `h→ = 𝟙`. -/
def trivialHecke (Bun Xo : Type) : HeckeCorrespondence ℚ ℚ Bun Xo where
  hecke := Xo × Bun
  hLeft := Prod.snd
  hRight := id
  fiberGr b :=
    { toFun := fun _ => grPt
      invFun := fun _ => ⟨b, rfl⟩
      left_inv := fun z => Subtype.ext z.2.symm
      right_inv := fun _ => Subsingleton.elim _ _ }

/-- For the trivial group every Hecke correspondence has `h→` bijective: all modifications are
trivial, since the fibres of `h→` are copies of `Gr_G = pt`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem hRight_bijective_of_trivial {Bun Xo : Type} (Hc : HeckeCorrespondence ℚ ℚ Bun Xo) :
    Function.Bijective Hc.hRight :=
  ⟨fun z z' h => congrArg Subtype.val ((Hc.fiberGr (Hc.hRight z')).injective
      (Subsingleton.elim _ _) : (⟨z, h⟩ : {w // Hc.hRight w = Hc.hRight z'}) = ⟨z', rfl⟩),
    fun b => ⟨((Hc.fiberGr b).symm grPt).1, ((Hc.fiberGr b).symm grPt).2⟩⟩

/-- The `G(O)`-equivariant objects of the model on `Gr_G`. -/
abbrev Spherical (H : Type) [CommRing H] [HopfAlgebra ℚ H] : Type _ :=
  (⊤ ⊓ model.IsEquivariant (AffineGrassmannian.arcAction ℚ H)).FullSubcategory

/-- The object `(0, 2)` on the point `Gr_G`. -/
def twoObj : Spherical ℚ where
  obj := ⟨(1, fun _ => 2)⟩
  property := And.intro trivial ⟨Iso.refl _⟩

/-- The constant Satake functor `V ↦ (0, 2)`. -/
abbrev twoSatake : FDRep ℚ Unit ⥤ Spherical ℚ :=
  (Functor.const (FDRep ℚ Unit)).obj twoObj

/-- The global kernel `F_V^glob = (0, 2)` of the trivial correspondence. -/
def twoKernel (Bun Xo : Type) : (trivialHecke Bun Xo).GlobalKernel model twoSatake where
  kernel := (Functor.const _).obj ⟨(1, fun _ => 2)⟩
  iso := Iso.refl _

/-- For the trivial group, `H_V(M) = pr^*M ⊗ F_V^glob`: `(d, φ) ↦ (d, φ ∘ pr · 2)`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem heckeFunctor_trivial {Bun Xo : Type} (V : FDRep ℚ Unit) (d : Multiplicative ℤ)
    (φ : Bun → ℚ) :
    ((twoKernel Bun Xo).heckeFunctor V).obj ⟨(d, φ)⟩ = ⟨(d, fun b => φ b.2 * 2)⟩ := by
  refine Discrete.ext (Prod.ext (mul_one d) (funext fun b => ?_))
  show ∑ᶠ z ∈ {z : Xo × Bun | z = b}, φ z.2 * 2 = φ b.2 * 2
  rw [finsum_mem_def, finsum_eq_single _ b ?_,
    Set.indicator_of_mem (show b ∈ {z : Xo × Bun | z = b} from rfl)]
  intro z hz
  exact Set.indicator_of_notMem (s := {z : Xo × Bun | z = b}) hz _

/-- A kernel whose restriction to a fibre `Gr_x^{P'}` is not the Satake sheaf is not a global
kernel: `(0, 3)` is not one when `S(V) = (0, 2)`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem not_globalKernel_three (V : FDRep ℚ Unit) :
    ¬ ∃ K : (trivialHecke Unit Unit).GlobalKernel model twoSatake,
      K.kernel.obj V = ⟨(1, fun _ => 3)⟩ := by
  rintro ⟨K, hK⟩
  obtain ⟨e⟩ := nonempty_kernel_fiber K ((), ())
  have h := congrFun (congrArg Prod.snd (Discrete.eq_of_hom (e.hom.app V))) ⟨((), ()), rfl⟩
  rw [Functor.comp_obj, hK] at h
  change (3 : ℚ) = 2 at h
  norm_num at h

/-- The trivial cocharacter. -/
def lam0 : ℚ →ₐc[ℚ] LaurentPolynomial ℚ := Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)

/-- For the trivial group every stratum `Hecke^λ` is all of `Hecke`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem stratum_trivial {Bun Xo : Type} (Hc : HeckeCorrespondence ℚ ℚ Bun Xo)
    (lam : ℚ →ₐc[ℚ] LaurentPolynomial ℚ) : Hc.stratum lam = Set.univ :=
  Set.eq_univ_of_forall fun z => by
    show Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩ ∈ AffineGrassmannian.cartanOrbit ℚ ℚ lam
    exact Set.mem_range.mpr ⟨1, Subsingleton.elim _ _⟩

/-- For the trivial group the minuscule Hecke functor is the pull–push along `h`:
`H(d, φ) = (d, φ ∘ pr_Bun)` on `Bun × X`.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem minusculeHeckeFunctor_trivial {Bun Xo : Type} (d : Multiplicative ℤ) (φ : Bun → ℚ) :
    ((trivialHecke Bun Xo).minusculeHeckeFunctor model lam0).obj ⟨(d, φ)⟩ =
      ⟨(d, fun b => φ b.1)⟩ := by
  have hmem : ∀ z, z ∈ (trivialHecke Bun Xo).stratum lam0 := fun z => by
    rw [stratum_trivial]; trivial
  refine Discrete.ext (Prod.ext rfl (funext fun b => ?_))
  show ∑ᶠ z ∈ {z : (trivialHecke Bun Xo).stratum lam0 | Prod.swap z.1 = b}, φ z.1.2 = φ b.1
  rw [finsum_mem_def, finsum_eq_single _ ⟨b.swap, hmem _⟩ ?_, Set.indicator_of_mem
    (show (⟨b.swap, hmem _⟩ : (trivialHecke Bun Xo).stratum lam0) ∈
      {z : (trivialHecke Bun Xo).stratum lam0 | Prod.swap z.1 = b} from Prod.swap_swap b)]
  · rfl
  intro z hz
  refine Set.indicator_of_notMem (fun h => hz (Subtype.ext ?_)) _
  have h' : Prod.swap z.1 = b := h
  show z.1 = b.swap
  rw [← h']
  exact (Prod.swap_swap (z.1 : Xo × Bun)).symm

/-- For the trivial group the minuscule Hecke functor sends the constant sheaf to the constant
sheaf.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem minusculeHeckeFunctor_unit {Bun Xo : Type} :
    ((trivialHecke Bun Xo).minusculeHeckeFunctor model lam0).obj (𝟙_ _) = 𝟙_ _ :=
  minusculeHeckeFunctor_trivial 1 fun _ => 1

/-- The Hopf algebra `ℚ[T, T⁻¹]` of `𝔾_m`. -/
abbrev Hgm : Type := LaurentPolynomial ℚ

/-- The value `g(T)` of a point `g : ℚ[T, T⁻¹] → R` of `𝔾_m`. -/
def evT {R : Type} [CommRing R] [Algebra ℚ R] (g : WithConv (Hgm →ₐ[ℚ] R)) : R :=
  g.ofConv (LaurentPolynomial.T 1)

/-- `(f ⋆ g)(Tⁿ) = f(Tⁿ) g(Tⁿ)`, `Tⁿ` being group-like. -/
theorem conv_T {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hgm →ₐ[ℚ] R)) (n : ℤ) :
    (f * g).ofConv (LaurentPolynomial.T n) =
      f.ofConv (LaurentPolynomial.T n) * g.ofConv (LaurentPolynomial.T n) := by
  rw [AlgHom.convMul_apply, LaurentPolynomial.T, AddMonoidAlgebra.comul_single]
  simp

/-- `(f ⋆ g)(T) = f(T) g(T)`. -/
theorem evT_mul {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hgm →ₐ[ℚ] R)) :
    evT (f * g) = evT f * evT g :=
  conv_T f g 1

/-- `1(T) = 1`. -/
theorem evT_one {R : Type} [CommRing R] [Algebra ℚ R] : evT (1 : WithConv (Hgm →ₐ[ℚ] R)) = 1 := by
  unfold evT
  rw [AlgHom.convOne_apply, LaurentPolynomial.T]
  simp

/-- `φ(T) φ(T⁻¹) = 1` for a `ℚ`-algebra map `φ` out of `ℚ[T, T⁻¹]`. -/
theorem map_T_mul_map_T_neg {R : Type} [CommRing R] [Algebra ℚ R] (φ : Hgm →ₐ[ℚ] R) :
    φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
  rw [← map_mul, ← LaurentPolynomial.T_add]
  simp

/-- `g(T) ≠ 0` for `g ∈ G(K)`. -/
theorem evT_ne_zero (g : LoopGroup ℚ Hgm ℚ) :
    evT (g : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) ≠ 0 := fun h => by
  have e := evT_mul (g : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) (↑g⁻¹)
  rw [Units.mul_inv, evT_one, h, zero_mul] at e
  exact one_ne_zero e

/-- The loop group of `𝔾_m` is commutative (`ℚ[T, T⁻¹]` is cocommutative). -/
theorem loop_comm (a b : LoopGroup ℚ Hgm ℚ) : a * b = b * a := by
  refine Units.ext (WithConv.ext (AddMonoidAlgebra.algHom_ext (fun n => ?_)
    (Subsingleton.elim _ _)))
  have h := conv_T (a : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) b n
  have h' := conv_T (b : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) a n
  rw [Units.val_mul, Units.val_mul]
  exact h.trans ((mul_comm _ _).trans h'.symm)

/-- The valuation `G(K) → ℤ` of `G = 𝔾_m`, `g ↦ ord_t g(T)`. -/
def loopOrd : LoopGroup ℚ Hgm ℚ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (evT (g : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ))).order
  map_one' := by
    rw [Units.val_one, evT_one, HahnSeries.order_one]
    rfl
  map_mul' a b := by
    rw [Units.val_mul, evT_mul, HahnSeries.order_mul_of_ne_zero
      (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr (evT_ne_zero a))
        (HahnSeries.leadingCoeff_ne_zero.mpr (evT_ne_zero b)))]
    rfl

/-- An arc `a ∈ G(O)` has `ord_t a(T) ≤ 0`, `a(T)` being a power series. -/
theorem loopOrd_arc_le (a : ArcGroup ℚ Hgm ℚ) :
    (loopOrd (ArcGroup.toLoopGroup ℚ Hgm ℚ a)).toAdd ≤ 0 := by
  let φ : Hgm →ₐ[ℚ] PowerSeries ℚ := (a : WithConv (Hgm →ₐ[ℚ] PowerSeries ℚ)).ofConv
  change (HahnSeries.ofPowerSeries ℤ ℚ (φ (LaurentPolynomial.T 1))).order ≤ 0
  refine HahnSeries.order_le_of_coeff_ne_zero ?_
  have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
  rw [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
  rw [h1]
  intro hc
  have := congrArg PowerSeries.constantCoeff (map_T_mul_map_T_neg φ)
  rw [map_mul, hc, zero_mul, map_one] at this
  exact zero_ne_one this

/-- Arcs have valuation `0`. -/
theorem loopOrd_arc (a : ArcGroup ℚ Hgm ℚ) : loopOrd (ArcGroup.toLoopGroup ℚ Hgm ℚ a) = 1 := by
  have h1 := loopOrd_arc_le a
  have h2 := loopOrd_arc_le a⁻¹
  rw [map_inv, map_inv, toAdd_inv] at h2
  exact le_antisymm h1 (neg_nonpos.mp h2)

/-- The valuation `Gr_{𝔾_m}(ℚ) = ℚ((t))^×/ℚ[[t]]^× → ℤ`, `g G(O) ↦ ord_t g(T)`. -/
def grOrd : AffineGrassmannian ℚ Hgm ℚ → ℤ :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun g => (loopOrd g).toAdd) fun a b h => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.mp h
    have hb : b = a * ArcGroup.toLoopGroup ℚ Hgm ℚ c := by rw [hc, mul_inv_cancel_left]
    show (loopOrd a).toAdd = (loopOrd b).toAdd
    rw [hb, map_mul, loopOrd_arc, mul_one]

/-- The cocharacter `λ = id : 𝔾_m → 𝔾_m`. -/
abbrev lamId : Hgm →ₐc[ℚ] LaurentPolynomial ℚ := BialgHom.id ℚ Hgm

/-- `t = t^λ ∈ G(K)` for `λ = id`. -/
abbrev tGm : LoopGroup ℚ Hgm ℚ := AffineGrassmannian.tPow ℚ Hgm lamId

/-- `ord t = 1`. -/
theorem loopOrd_tGm : loopOrd tGm = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd
    (LaurentPolynomial.toLaurentSeriesAlgHom ℚ (LaurentPolynomial.T 1)).order = _
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, map_one, one_mul]
  exact congrArg Multiplicative.ofAdd (HahnSeries.order_single one_ne_zero)

/-- `ord(tⁿ G(O)) = n`. -/
theorem grOrd_tGm_zpow (n : ℤ) : grOrd (QuotientGroup.mk (tGm ^ n)) = n := by
  show (loopOrd (tGm ^ n)).toAdd = n
  rw [map_zpow, loopOrd_tGm, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]

/-- `ord(t G(O)) = 1`. -/
theorem grOrd_tGm : grOrd (QuotientGroup.mk tGm) = 1 := by
  have := grOrd_tGm_zpow 1
  rwa [zpow_one] at this

/-- For `𝔾_m` the Cartan orbit of `λ = id` is the point `t G(O)`. -/
theorem mem_cartanOrbit_lamId {x : AffineGrassmannian ℚ Hgm ℚ} :
    x ∈ AffineGrassmannian.cartanOrbit ℚ Hgm lamId ↔ x = QuotientGroup.mk tGm := by
  constructor
  · rintro ⟨a, rfl⟩
    show (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ Hgm ℚ a * tGm) : AffineGrassmannian ℚ Hgm ℚ) = _
    rw [loop_comm]
    exact QuotientGroup.mk_mul_of_mem _ ⟨a, rfl⟩
  · rintro rfl
    refine ⟨1, ?_⟩
    show (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ Hgm ℚ 1 * tGm) : AffineGrassmannian ℚ Hgm ℚ) = _
    rw [map_one, one_mul]

/-- The Hecke correspondence of `G = 𝔾_m` (as in the witness module, over any `X°`):
`Bun = Pic = ℤ`, `Hecke = (X° × ℤ) × Gr_{𝔾_m}`, `h→ = pr`, `h←(x, d, g) = d − ord g`. -/
def gmHecke (Xo : Type) : HeckeCorrespondence ℚ Hgm ℤ Xo where
  hecke := (Xo × ℤ) × AffineGrassmannian ℚ Hgm ℚ
  hLeft z := z.1.2 - grOrd z.2
  hRight := Prod.fst
  fiberGr b :=
    { toFun := fun z => z.1.2
      invFun := fun g => ⟨(b, g), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
      right_inv := fun _ => rfl }

/-- For `𝔾_m` the stratum of `λ = id` is the locus of the modification `t`: `(x, P', g)` lies in
it exactly when `g = t G(O)`.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gmHecke_mem_stratum_iff {Xo : Type} (z : (gmHecke Xo).hecke) :
    z ∈ (gmHecke Xo).stratum lamId ↔ z.2 = QuotientGroup.mk tGm :=
  mem_cartanOrbit_lamId

/-- For `𝔾_m` the stratum of `λ = id` excludes the base point `1 · G(O)` of each fibre
(`ord 1 = 0 ≠ 1 = ord t`), so it is not all of `Hecke`.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gmHecke_basePoint_not_mem_stratum {Xo : Type} (x : Xo) (d : ℤ) :
    ((x, d), QuotientGroup.mk 1) ∉ (gmHecke Xo).stratum lamId := fun h => by
  have e := congrArg grOrd ((gmHecke_mem_stratum_iff _).mp h)
  have e1 : grOrd (QuotientGroup.mk tGm) = 1 := by
    have := grOrd_tGm_zpow 1
    rwa [zpow_one] at this
  have e0 : grOrd (QuotientGroup.mk 1) = 0 := by
    show (loopOrd 1).toAdd = 0
    rw [map_one, toAdd_one]
  change grOrd (QuotientGroup.mk 1) = grOrd (QuotientGroup.mk tGm) at e
  rw [e0, e1] at e
  exact zero_ne_one e

/-- The pull–push along the whole correspondence, `M ↦ (swap ∘ h→)_! h←^* M`, with no
restriction to a stratum. -/
def wholePullPush {Bun Xo : Type} (Hc : HeckeCorrespondence ℚ Hgm Bun Xo) :
    model.D Bun ⥤ model.D (Bun × Xo) :=
  model.pull (TypeCat.ofHom Hc.hLeft) ⋙ model.pushShriek (TypeCat.ofHom fun z => (Hc.hRight z).swap)

/-- For `𝔾_m` and `λ = id` the minuscule Hecke functor sends the constant sheaf to the constant
sheaf: over each `(P', x)` the stratum is the one modification `t`.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gm_minusculeHeckeFunctor_unit {Xo : Type} :
    ((gmHecke Xo).minusculeHeckeFunctor model lamId).obj (𝟙_ _) = 𝟙_ _ := by
  refine Discrete.ext (Prod.ext rfl (funext fun b => ?_))
  let z₀ : (gmHecke Xo).stratum lamId :=
    ⟨(b.swap, QuotientGroup.mk tGm), mem_cartanOrbit_lamId.mpr rfl⟩
  show ∑ᶠ z ∈ {z : (gmHecke Xo).stratum lamId | Prod.swap z.1.1 = b}, (1 : ℚ) = 1
  rw [finsum_mem_def, finsum_eq_single _ z₀ ?_, Set.indicator_of_mem
    (show z₀ ∈ {z : (gmHecke Xo).stratum lamId | Prod.swap z.1.1 = b} from Prod.swap_swap b)]
  intro z hz
  refine Set.indicator_of_notMem (fun h => hz (Subtype.ext (Prod.ext ?_ ?_))) _
  · have h' : Prod.swap z.1.1 = b := h
    show z.1.1 = b.swap
    rw [← h', Prod.swap_swap]
  · exact (gmHecke_mem_stratum_iff z.1).mp z.2

/-- For `𝔾_m` the pull–push of the constant sheaf along the whole correspondence is `0`: each
fibre `Gr_{𝔾_m} ≅ ℤ` is infinite, and the model's `f_!` of the constant function over an infinite
fibre is `0`.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gm_wholePullPush_unit {Xo : Type} :
    (wholePullPush (gmHecke Xo)).obj (𝟙_ _) = ⟨(1, 0)⟩ := by
  refine Discrete.ext (Prod.ext rfl (funext fun b => ?_))
  show ∑ᶠ z ∈ {z : (gmHecke Xo).hecke | Prod.swap z.1 = b}, (1 : ℚ) = 0
  refine finsum_mem_eq_zero_of_infinite ?_
  rw [Function.support_const one_ne_zero, Set.inter_univ]
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ =>
    ((b.swap, QuotientGroup.mk (tGm ^ n)) : (gmHecke Xo).hecke)) (fun m n h => ?_)
    fun n => Prod.swap_swap b
  have e := congrArg (fun z : (gmHecke Xo).hecke => grOrd z.2) h
  simpa only [grOrd_tGm_zpow] using e

/-- For `𝔾_m` and `λ = id` the minuscule Hecke functor is not the pull–push along the whole
correspondence: the restriction to the stratum `Hecke^λ` matters.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gm_minusculeHeckeFunctor_ne_whole :
    (gmHecke Unit).minusculeHeckeFunctor model lamId ≠ wholePullPush (gmHecke Unit) := fun h => by
  have e := congrArg (fun Φ : model.D ℤ ⥤ model.D (ℤ × Unit) => Φ.obj (𝟙_ _)) h
  simp only [gm_minusculeHeckeFunctor_unit, gm_wholePullPush_unit] at e
  have := congrFun (congrArg Prod.snd (congrArg Discrete.as e)) (0, ())
  exact one_ne_zero this

/-- `G(O)` fixes every point of `Gr_{𝔾_m}` (the loop group of `𝔾_m` is commutative). -/
theorem arc_smul_gm (a : ArcGroup ℚ Hgm ℚ) (x : AffineGrassmannian ℚ Hgm ℚ) :
    ArcGroup.toLoopGroup ℚ Hgm ℚ a • x = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    show (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ Hgm ℚ a * g) : AffineGrassmannian ℚ Hgm ℚ) = _
    rw [loop_comm]
    exact QuotientGroup.mk_mul_of_mem _ ⟨a, rfl⟩

open Classical in
/-- The skyscraper `δ_{t G(O)}` on `Gr_{𝔾_m}`, the IC sheaf of `Orb_id = {t G(O)}`. It is
isomorphic to its translates by `G(O)`, which fixes every point. -/
def skyObj : Spherical Hgm where
  obj := ⟨(1, fun x => if x = QuotientGroup.mk tGm then 1 else 0)⟩
  property := And.intro trivial ⟨eqToIso (Discrete.ext (Prod.ext rfl (funext fun p => by
    show (if ArcGroup.toLoopGroup ℚ Hgm ℚ p.1 • p.2 = QuotientGroup.mk tGm then (1 : ℚ) else 0) =
      if p.2 = QuotientGroup.mk tGm then 1 else 0
    rw [arc_smul_gm])))⟩

/-- The Satake functor `V ↦ δ_{t G(O)}` (the weight-`1` part of `V` for `ℚˣ`, here for the
trivial group of representations). -/
abbrev skySatake : FDRep ℚ Unit ⥤ Spherical Hgm :=
  (Functor.const (FDRep ℚ Unit)).obj skyObj

open Classical in
/-- The global kernel `F_V^glob = 1 ⊠ δ_{t G(O)}` of the `𝔾_m` correspondence. -/
def gmSkyKernel (Xo : Type) : (gmHecke Xo).GlobalKernel model skySatake where
  kernel := (Functor.const _).obj ⟨(1, fun z => if z.2 = QuotientGroup.mk tGm then 1 else 0)⟩
  iso := Iso.refl _

/-- For `𝔾_m` with `F_V^glob = 1 ⊠ δ_{t G(O)}`, `H_V(δ_0) = δ_{(x, 1)}`: the Hecke functor pulls
back along the modification `h←(x, d, g) = d − ord g`, so the degree of the line bundle moves by
`ord t = 1`. Pulling back along `pr_Bun ∘ h→` instead would give `δ_{(x, 0)}`.
Catalogue: rt-con-hecke-correspondence-2. -/
theorem gm_heckeFunctor_delta (V : FDRep ℚ Unit) :
    ((gmSkyKernel Unit).heckeFunctor V).obj (delta (0 : ℤ)) = delta ((), (1 : ℤ)) := by
  classical
  refine Discrete.ext (Prod.ext (mul_one (1 : Multiplicative ℤ)) (funext fun b => ?_))
  let z₀ : (gmHecke Unit).hecke := (b, QuotientGroup.mk tGm)
  show ∑ᶠ z ∈ {z : (gmHecke Unit).hecke | z.1 = b},
      (if z.1.2 - grOrd z.2 = 0 then (1 : ℚ) else 0) *
        (if z.2 = QuotientGroup.mk tGm then 1 else 0) = if b = ((), 1) then 1 else 0
  rw [finsum_mem_def, finsum_eq_single _ z₀ ?_,
    Set.indicator_of_mem (show z₀ ∈ {z : (gmHecke Unit).hecke | z.1 = b} from rfl)]
  · show (if b.2 - grOrd (QuotientGroup.mk tGm) = 0 then (1 : ℚ) else 0) *
      (if (QuotientGroup.mk tGm : AffineGrassmannian ℚ Hgm ℚ) = QuotientGroup.mk tGm then 1 else 0)
        = _
    rw [grOrd_tGm, if_pos rfl, mul_one]
    obtain ⟨⟨⟩, d⟩ := b
    simp only [sub_eq_zero, Prod.mk.injEq, true_and]
  intro z hz
  by_cases h : z.1 = b
  · rw [Set.indicator_of_mem (show z ∈ {z : (gmHecke Unit).hecke | z.1 = b} from h)]
    have h2 : z.2 ≠ QuotientGroup.mk tGm := fun h2 => hz (Prod.ext h h2)
    rw [if_neg h2, mul_zero]
  · exact Set.indicator_of_notMem (s := {z : (gmHecke Unit).hecke | z.1 = b}) h _

/-- For `GL_1 = 𝔾_m` and `λ = ω_1 = id`, the minuscule Hecke functor sends the skyscraper at degree
`0` of `Bun_1 = ℤ` to the skyscraper at degree `1`: the modification of colength one.
Catalogue: rt-con-minuscule-hecke-functor. -/
theorem gm_minusculeHeckeFunctor_delta :
    ((gmHecke Unit).minusculeHeckeFunctor model lamId).obj (delta (0 : ℤ)) =
      delta ((1 : ℤ), ()) := by
  refine Discrete.ext (Prod.ext rfl (funext fun b => ?_))
  let z₀ : (gmHecke Unit).stratum lamId :=
    ⟨(b.swap, QuotientGroup.mk tGm), mem_cartanOrbit_lamId.mpr rfl⟩
  show ∑ᶠ z ∈ {z : (gmHecke Unit).stratum lamId | Prod.swap z.1.1 = b},
      (if z.1.1.2 - grOrd z.1.2 = 0 then (1 : ℚ) else 0) = if b = (1, ()) then 1 else 0
  rw [finsum_mem_def, finsum_eq_single _ z₀ ?_, Set.indicator_of_mem
    (show z₀ ∈ {z : (gmHecke Unit).stratum lamId | Prod.swap z.1.1 = b} from Prod.swap_swap b)]
  · show (if b.1 - grOrd (QuotientGroup.mk tGm) = 0 then (1 : ℚ) else 0) = _
    rw [grOrd_tGm]
    obtain ⟨d, ⟨⟩⟩ := b
    simp only [sub_eq_zero, Prod.mk.injEq, and_true]
  intro z hz
  refine Set.indicator_of_notMem (fun h => hz (Subtype.ext (Prod.ext ?_ ?_))) _
  · have h' : Prod.swap z.1.1 = b := h
    show z.1.1 = b.swap
    rw [← h', Prod.swap_swap]
  · exact (gmHecke_mem_stratum_iff z.1).mp z.2

/-- `V_E` on `X = 𝔽₂`, ramified at `y = 0` (value `5` there, `2` elsewhere). -/
def eRam : FDRep ℚ Unit → model.D (Fin 2) := fun _ => ⟨(1, fun x => if x = 0 then 5 else 2)⟩

/-- `V_E = (0, 3)` on `X = 𝔽₂`. -/
def eThree : FDRep ℚ Unit → model.D (Fin 2) := fun _ => ⟨(1, fun _ => 3)⟩

/-- With Hecke functors over `X ∖ y`, every `M` is a Hecke eigensheaf for the kernel `2` and any
`E` with `E|_{X∖y} = 2`, whatever `E` is at `y`.
Catalogue: rt-con-hecke-functors-hecke-property-modified-local-system-ramified. -/
theorem isRamifiedEigensheaf_trivial (d : Multiplicative ℤ) (c : ℚ) :
    (twoKernel Unit {x : Fin 2 // x ≠ 0}).IsRamifiedEigensheaf eRam
      (⟨(d, fun _ => c)⟩ : model.D Unit) := fun V =>
  ⟨eqToIso (by
    rw [heckeFunctor_trivial]
    refine Discrete.ext (Prod.ext (one_mul d).symm (funext fun b => ?_))
    show c * 2 = (if b.1.1 = 0 then (5 : ℚ) else 2) * c
    rw [if_neg b.1.2, mul_comm])⟩

/-- With eigenvalue `E|_{X∖y} = 3 ≠ 2`, the sheaf `(0, 1)` is not a Hecke eigensheaf.
Catalogue: rt-con-hecke-functors-hecke-property-modified-local-system-ramified. -/
theorem not_isRamifiedEigensheaf_three (V : FDRep ℚ Unit) :
    ¬ (twoKernel Unit {x : Fin 2 // x ≠ 0}).IsRamifiedEigensheaf eThree
      (⟨(1, fun _ => 1)⟩ : model.D Unit) := fun h => by
  obtain ⟨e⟩ := h V
  rw [heckeFunctor_trivial] at e
  have := congrFun (congrArg Prod.snd (Discrete.eq_of_hom e.hom)) (⟨1, by decide⟩, ())
  change (1 : ℚ) * 2 = 3 * 1 at this
  norm_num at this

/-- `'xH_n^λ` on a point, `n = 1`, `g = 2` (`dim Bun_1 = 1`): `(0, 3) ↦ (−1, 3 · 2 · 1)`, the shift
`[dim Bun_n]` lowering the degree by `n²(g − 1) = 1`.
Catalogue: rt-con-hecke-functor-q-stacks-xh-n. -/
theorem primeHeckeFunctor_point :
    (model.primeHeckeFunctor (𝟙 Unit) (𝟙 Unit) (𝟙 Unit) ⟨(1, fun _ => 2)⟩ ⟨(1, fun _ => 1)⟩
      1 2).obj ⟨(1, fun _ => 3)⟩ = ⟨(Multiplicative.ofAdd (-1), fun _ => 6)⟩ := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  show (∑ᶠ x ∈ {x : Unit | x = y}, (3 : ℚ) * 2) * 1 = 6
  rw [finsum_mem_def, finsum_eq_single _ y (fun x hx => absurd (Subsingleton.elim x y) hx),
    Set.indicator_of_mem (show y ∈ {x : Unit | x = y} from rfl)]
  norm_num

/-- `'xH_n^λ` on a point, `n = 2`, `g = 2` (`dim Bun_2 = 4`): the degree drops by `n²(g − 1) = 4`.
Catalogue: rt-con-hecke-functor-q-stacks-xh-n. -/
theorem primeHeckeFunctor_point_rank_two :
    (model.primeHeckeFunctor (𝟙 Unit) (𝟙 Unit) (𝟙 Unit) ⟨(1, fun _ => 2)⟩ ⟨(1, fun _ => 1)⟩
      2 2).obj ⟨(1, fun _ => 3)⟩ = ⟨(Multiplicative.ofAdd (-4), fun _ => 6)⟩ := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  show (∑ᶠ x ∈ {x : Unit | x = y}, (3 : ℚ) * 2) * 1 = 6
  rw [finsum_mem_def, finsum_eq_single _ y (fun x hx => absurd (Subsingleton.elim x y) hx),
    Set.indicator_of_mem (show y ∈ {x : Unit | x = y} from rfl)]
  norm_num

/-- `'xH_n^λ` on a point, `n = 1`, `g = 0` (`dim Bun_1 = −1`): `(0, 3) ↦ (1, 3 · 2 · 1)`, the
degree RISING by one, since `n²(g − 1)` is computed in `ℤ`.
Catalogue: rt-con-hecke-functor-q-stacks-xh-n. -/
theorem primeHeckeFunctor_point_genus_zero :
    (model.primeHeckeFunctor (𝟙 Unit) (𝟙 Unit) (𝟙 Unit) ⟨(1, fun _ => 2)⟩ ⟨(1, fun _ => 1)⟩
      1 0).obj ⟨(1, fun _ => 3)⟩ = ⟨(Multiplicative.ofAdd 1, fun _ => 6)⟩ := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  show (∑ᶠ x ∈ {x : Unit | x = y}, (3 : ℚ) * 2) * 1 = 6
  rw [finsum_mem_def, finsum_eq_single _ y (fun x hx => absurd (Subsingleton.elim x y) hx),
    Set.indicator_of_mem (show y ∈ {x : Unit | x = y} from rfl)]
  norm_num

/-- `'xH_n^λ` on a point, `n = 1`, `g = 2`, with the twist `Q_ℓ(dim Bun_n/2)` played by `(0, 5)`:
`(0, 3) ↦ (−1, 3 · 2 · 5)`, the twist multiplying the value.
Catalogue: rt-con-hecke-functor-q-stacks-xh-n. -/
theorem primeHeckeFunctor_point_tate :
    (model.primeHeckeFunctor (𝟙 Unit) (𝟙 Unit) (𝟙 Unit) ⟨(1, fun _ => 2)⟩ ⟨(1, fun _ => 5)⟩
      1 2).obj ⟨(1, fun _ => 3)⟩ = ⟨(Multiplicative.ofAdd (-1), fun _ => 30)⟩ := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  show (∑ᶠ x ∈ {x : Unit | x = y}, (3 : ℚ) * 2) * 5 = 30
  rw [finsum_mem_def, finsum_eq_single _ y (fun x hx => absurd (Subsingleton.elim x y) hx),
    Set.indicator_of_mem (show y ∈ {x : Unit | x = y} from rfl)]
  norm_num

/-- The point `x` is not in `X ∖ x`.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem not_mem_puncture {X : Scheme.{u}} (x : X) (hx : IsClosed ({x} : Set X)) :
    x ∉ X.puncture x hx :=
  fun h => h rfl

/-- Every other point is in `X ∖ x`.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem mem_puncture_of_ne {X : Scheme.{u}} (x y : X) (hx : IsClosed ({x} : Set X)) (hy : y ≠ x) :
    y ∈ X.puncture x hx :=
  hy

/-- Two maps `X ⟶ Y` agreeing on `X ∖ x` glue to a map `X(x) ⟶ Y` restricting to them on `X₋`
and `X₊`, even when they differ at `x`.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem nonseparatedCurve_glue {X Y : Scheme.{u}} (x : X) (hx : IsClosed ({x} : Set X))
    (f g : X ⟶ Y) (h : (X.puncture x hx).ι ≫ f = (X.puncture x hx).ι ≫ g) :
    ∃ φ : X.nonseparatedCurve x hx ⟶ Y,
      (pushout.inl _ _ : X ⟶ X.nonseparatedCurve x hx) ≫ φ = f ∧
        (pushout.inr _ _ : X ⟶ X.nonseparatedCurve x hx) ≫ φ = g :=
  ⟨pushout.desc f g h, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- The point of `Spec K`, `K` a field, is closed. -/
theorem isClosed_specField (K : Type u) [Field K] :
    IsClosed ({default} : Set (Spec (.of K))) := by
  rw [Set.eq_univ_of_forall fun y => Set.mem_singleton_iff.mpr (Unique.eq_default y)]
  exact isClosed_univ

/-- The doubled point: for `X = Spec K` (`K` a field, `x` its point, so `X ∖ x = ∅` and
`X(x) = X ⊔ X`), the two copies `x₋ = inl x` and `x₊ = inr x` of `x` in `X(x)` differ. Gluing along
all of `X` (the pushout of `𝟙 X` with itself) identifies them.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem nonseparatedCurve_inl_ne_inr (K : Type u) [Field K] :
    (pushout.inl _ _ : Spec (.of K) ⟶ (Spec (.of K)).nonseparatedCurve default
        (isClosed_specField K)) default ≠
      (pushout.inr _ _ : Spec (.of K) ⟶ (Spec (.of K)).nonseparatedCurve default
        (isClosed_specField K)) default := fun h => by
  let X := Spec (.of K)
  have : IsEmpty ((X.puncture default (isClosed_specField K)).toScheme) :=
    ⟨fun y => y.2 (Unique.eq_default _)⟩
  let U := X.puncture default (isClosed_specField K)
  let φ : pushout U.ι U.ι ⟶ X ⨿ X :=
    pushout.desc (f := U.ι) (g := U.ι) coprod.inl coprod.inr
      ((isInitialOfIsEmpty (X := U.toScheme)).hom_ext _ _)
  have e : (pushout.inl U.ι U.ι ≫ φ) default = (pushout.inr U.ι U.ι ≫ φ) default := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg (fun p => φ p) h
  rw [show pushout.inl U.ι U.ι ≫ φ = coprod.inl from pushout.inl_desc _ _ _,
    show pushout.inr U.ι U.ι ≫ φ = coprod.inr from pushout.inr_desc _ _ _] at e
  exact inl_ne_inr X X _ _ e

/-- The fibre of the legs of the Iwahori Hecke correspondence over `(P₋, P₊)` is the set of gluing
isomorphisms `φ : res P₋ ⟶ res P₊` on `X ∖ x`, not a point.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem iwahoriHecke_fiber_equiv {B B₀ : Type} [Groupoid.{0} B] [Groupoid.{0} B₀] (res : B ⥤ B₀)
    (a b : B) :
    Nonempty ({z : Comma res res // (iwahoriHeckeCorrespondence res).obj z = (a, b)} ≃
      (res.obj a ⟶ res.obj b)) :=
  ⟨{ toFun := fun z => eqToHom (congrArg res.obj (congrArg Prod.fst z.2)).symm ≫ z.1.hom ≫
        eqToHom (congrArg res.obj (congrArg Prod.snd z.2))
     invFun := fun φ => ⟨⟨a, b, φ⟩, rfl⟩
     left_inv := by
       rintro ⟨⟨l, r, φ⟩, hz⟩
       obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
       exact Subtype.ext (congrArg (Comma.mk (L := res) (R := res) l r)
         ((Category.id_comp _).trans (Category.comp_id φ)))
     right_inv := fun φ => (Category.id_comp _).trans (Category.comp_id φ) }⟩

/-- One bundle `P` on `X ∖ x` with automorphism group `ℤ/2`. -/
abbrev autTwo : Type := SingleObj (Multiplicative (ZMod 2))

/-- The restriction from two rigid bundles on `X` to the one bundle on `X ∖ x`. -/
abbrev resTwo : Discrete Bool ⥤ autTwo := (Functor.const _).obj (SingleObj.star _)

/-- Restriction of two rigid bundles `P₋ ≠ P₊` to one bundle on `X ∖ x` with automorphism group
`ℤ/2`: there are two points of `Bun_G(X(x))` over `(P₋, P₊)`, one for each gluing `φ`. The strict
fibre product (a point) and a correspondence with equal legs (empty) both fail.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
theorem iwahoriHecke_fiber_card_two :
    Nat.card {z : Comma resTwo resTwo //
      (iwahoriHeckeCorrespondence resTwo).obj z = (⟨false⟩, ⟨true⟩)} = 2 := by
  obtain ⟨e⟩ := iwahoriHecke_fiber_equiv resTwo ⟨false⟩ ⟨true⟩
  rw [Nat.card_congr e]
  exact Nat.card_zmod 2

end HeckeFunctorSanity
