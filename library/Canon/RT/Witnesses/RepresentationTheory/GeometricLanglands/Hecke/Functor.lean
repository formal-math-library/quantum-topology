import Canon.RepresentationTheory.GeometricLanglands.Hecke.Functor
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.RepresentationTheory.FDRep

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HopfAlgebra WithConv

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Hecke.Functor

/-- The Hopf algebra `ℚ[T, T⁻¹]` of `𝔾_m`. -/
abbrev Hgm : Type := LaurentPolynomial ℚ

/-- The value `g(T)` of a point `g : ℚ[T, T⁻¹] → R` of `𝔾_m`. -/
def evT {R : Type} [CommRing R] [Algebra ℚ R] (g : WithConv (Hgm →ₐ[ℚ] R)) : R :=
  g.ofConv (LaurentPolynomial.T 1)

/-- `(f ⋆ g)(T) = f(T) g(T)`: `T` is group-like. -/
theorem evT_mul {R : Type} [CommRing R] [Algebra ℚ R] (f g : WithConv (Hgm →ₐ[ℚ] R)) :
    evT (f * g) = evT f * evT g := by
  unfold evT
  rw [AlgHom.convMul_apply, LaurentPolynomial.T, AddMonoidAlgebra.comul_single]
  simp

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
theorem evT_ne_zero (g : LoopGroup ℚ Hgm ℚ) : evT (g : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) ≠ 0 :=
  fun h => by
    have e := evT_mul (g : WithConv (Hgm →ₐ[ℚ] LaurentSeries ℚ)) (↑g⁻¹)
    rw [Units.mul_inv, evT_one, h, zero_mul] at e
    exact one_ne_zero e

/-- The valuation `G(K) → ℤ` of `G = 𝔾_m`, `g ↦ ord_t g(T)`, as a homomorphism. -/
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

/-- An arc `a ∈ G(O)` has `ord_t a(T) ≤ 0`: `a(T)` is a unit power series. -/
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

/-- Arcs have valuation `0`: `G(O) ⊆ ker(ord)`. -/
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

/-- `ord(g G(O)) = ord_t g(T)`. -/
theorem grOrd_mk (g : LoopGroup ℚ Hgm ℚ) :
    grOrd (QuotientGroup.mk g) = (loopOrd g).toAdd := rfl

/-- The valuation is `G(O)`-invariant: the `G(O)`-orbits of `Gr_{𝔾_m}` are its fibres. -/
theorem grOrd_smul (a : ArcGroup ℚ Hgm ℚ) (x : AffineGrassmannian ℚ Hgm ℚ) :
    grOrd (ArcGroup.toLoopGroup ℚ Hgm ℚ a • x) = grOrd x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, grOrd_mk, grOrd_mk, map_mul, loopOrd_arc, one_mul]

/-- `ord(t G(O)) = 1`: `t^λ` for `λ = id` has valuation `1`. -/
theorem grOrd_tPow :
    grOrd (QuotientGroup.mk (AffineGrassmannian.tPow ℚ Hgm (BialgHom.id ℚ Hgm))) = 1 := by
  rw [grOrd_mk]
  change (LaurentPolynomial.toLaurentSeriesAlgHom ℚ (LaurentPolynomial.T 1)).order = 1
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, map_one, one_mul]
  exact HahnSeries.order_single one_ne_zero

/-- The projective line `ℙ¹(ℚ)`, the points of the curve `X = ℙ¹` (no level points: `X° = X`). -/
abbrev P1 : Type := Projectivization ℚ (Fin 2 → ℚ)

/-- Model: the Hecke correspondence `Bun ← Hecke → X° × Bun` of `G = 𝔾_m` on `X = ℙ¹` over `ℚ`,
on `ℚ`-points: `Bun = Pic(ℙ¹) = ℤ`, `Hecke = (ℙ¹ × ℤ) × Gr_{𝔾_m}`, `h→ = pr`, and
`h←(x, d, g) = d − ord g` (`P = P'(−n·x)`); each fibre of `h→` is `Gr_{𝔾_m}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose (the torus case).
Catalogue: rt-con-hecke-correspondence-2. -/
def gmHecke : HeckeCorrespondence ℚ Hgm ℤ P1 where
  hecke := (P1 × ℤ) × AffineGrassmannian ℚ Hgm ℚ
  hLeft z := z.1.2 - grOrd z.2
  hRight := Prod.fst
  fiberGr b :=
    { toFun := fun z => z.1.2
      invFun := fun g => ⟨(b, g), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
      right_inv := fun _ => rfl }

/-- The modification at `t ∈ Gr_x` lowers the degree by one. -/
theorem gmHecke_hLeft_tPow (x : P1) (d : ℤ) :
    gmHecke.hLeft ((x, d), QuotientGroup.mk (AffineGrassmannian.tPow ℚ Hgm (BialgHom.id ℚ Hgm))) =
      d - 1 := by
  show d - grOrd _ = d - 1
  rw [grOrd_tPow]

/-- Non-degeneracy: `h←` is not `h→` followed by the projection to `Bun`. -/
theorem gmHecke_hLeft_ne : gmHecke.hLeft ≠ fun z => (gmHecke.hRight z).2 := fun h => by
  have e := congrFun h ((Projectivization.mk ℚ (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)),
    0), QuotientGroup.mk (AffineGrassmannian.tPow ℚ Hgm (BialgHom.id ℚ Hgm)))
  rw [gmHecke_hLeft_tPow] at e
  exact absurd e (by decide)

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X` (families `(M_x)_{x ∈ X}`, indexed
through `ULift` so that objects and morphisms live in one universe). -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

/-- Naturality of `(pushIdIso M y).inv` in `M`. -/
theorem pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- The weight space `V_n = {v | ρ(c) v = cⁿ v for all c}` of a representation `V` of the dual
group `^LG = 𝔾_m` (points `ℚ^×`). -/
def weightSpace (V : FDRep ℚ ℚˣ) (n : ℤ) : Submodule ℚ V :=
  ⨅ c : ℚˣ, LinearMap.ker (V.ρ c - ((c : ℚ) ^ n) • LinearMap.id)

/-- Membership in the weight space `V_n`. -/
theorem mem_weightSpace {V : FDRep ℚ ℚˣ} {n : ℤ} {v : V} :
    v ∈ weightSpace V n ↔ ∀ c : ℚˣ, V.ρ c v = ((c : ℚ) ^ n) • v := by
  simp [weightSpace, Submodule.mem_iInf, sub_eq_zero]

/-- A map of representations commutes with the action. -/
theorem hom_ρ {V W : FDRep ℚ ℚˣ} (f : V ⟶ W) (c : ℚˣ) (v : V) :
    f.hom.hom.hom (V.ρ c v) = W.ρ c (f.hom.hom.hom v) := by
  have := congrArg (fun φ => φ.hom.hom) (f.comm c)
  exact LinearMap.congr_fun this v

/-- `f : V ⟶ W` restricted to weight spaces, `V_n → W_n`. -/
def weightMap {V W : FDRep ℚ ℚˣ} (f : V ⟶ W) (n : ℤ) : weightSpace V n →ₗ[ℚ] weightSpace W n :=
  f.hom.hom.hom.restrict fun v hv => mem_weightSpace.mpr fun c => by
    rw [← hom_ρ, mem_weightSpace.mp hv c, map_smul]

/-- `V ↦ (V_n)_{n ∈ ℤ}`, the weight decomposition. -/
def weightFunctor : FDRep ℚ ℚˣ ⥤ (Discrete ℤ ⥤ ModuleCat.{0} ℚ) where
  obj V := Discrete.functor fun n => ModuleCat.of ℚ (weightSpace V n)
  map f := Discrete.natTrans fun n => ModuleCat.ofHom (weightMap f n.as)
  map_id V := by
    ext n v
    rfl
  map_comp f g := by
    ext n v
    rfl

/-- `Gr_{𝔾_m} → ℤ` on index categories. -/
def ordIdx : Discrete (ULift.{1} (AffineGrassmannian ℚ Hgm ℚ)) ⥤ Discrete ℤ :=
  Discrete.functor fun x => ⟨grOrd x.down⟩

/-- The Satake sheaf `S(V)` on `Gr_{𝔾_m}`: stalk `V_n` at the points of valuation `n`, i.e.
`S(V) = ⊕_n V_n ⊗ δ_{t^n}` (the orbits `Orb_n = {t^n}` are points). -/
def satakeSheaf : FDRep ℚ ℚˣ ⥤ Sh (AffineGrassmannian ℚ Hgm ℚ) :=
  weightFunctor ⋙ (Functor.whiskeringLeft _ _ _).obj ordIdx

/-- `S(V)` is `G(O)`-equivariant: the valuation is `G(O)`-invariant. -/
def satakeSheaf_equivariant (V : FDRep ℚ ℚˣ) :
    (shModel.pull (AffineGrassmannian.arcAction ℚ Hgm)).obj (satakeSheaf.obj V) ≅
      (shModel.pull (CartesianMonoidalCategory.snd _ _)).obj (satakeSheaf.obj V) :=
  Discrete.natIso fun _ => (weightFunctor.obj V).mapIso (Discrete.eqToIso (grOrd_smul _ _))

/-- Geometric Satake for `G = 𝔾_m` (`^LG = 𝔾_m`): `Rep(𝔾_m) → Sph`, `V ↦ ⊕_n V_n ⊗ δ_{t^n}`. -/
def satakeGm : FDRep ℚ ℚˣ ⥤
    ((⊤ : ObjectProperty (shModel.D (AffineGrassmannian ℚ Hgm ℚ))) ⊓
      shModel.IsEquivariant (AffineGrassmannian.arcAction ℚ Hgm)).FullSubcategory :=
  ObjectProperty.lift _ satakeSheaf fun V => ⟨trivial, ⟨satakeSheaf_equivariant V⟩⟩

/-- Model: the global kernel `F_V^glob = 1 ⊠ S(V)` on `Hecke = (ℙ¹ × Bun) × Gr_{𝔾_m}` for the
geometric Satake functor of `𝔾_m`, `S(V) = ⊕_n V_n ⊗ δ_{t^n}`: its stalk at `(x, P', g)` is the
weight space `V_{ord g}`, and on each fibre of `h→` it restricts to `S(V)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose (the torus case).
Catalogue: rt-con-hecke-correspondence-2. -/
def gmKernel : gmHecke.GlobalKernel shModel satakeGm where
  kernel := satakeGm ⋙ ObjectProperty.ι _ ⋙ shModel.pull gmHecke.position
  iso := Iso.refl _

/-- The stalk of `F_V^glob` at `(x, P', g)` is the weight space `V_{ord g}`. -/
theorem gmKernel_stalk (V : FDRep ℚ ℚˣ) (z : (P1 × ℤ) × AffineGrassmannian ℚ Hgm ℚ) :
    (gmKernel.kernel.obj V).obj ⟨⟨z⟩⟩ = ModuleCat.of ℚ (weightSpace V (grOrd z.2)) :=
  rfl

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Hecke.Functor
