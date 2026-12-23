import Canon.AlgebraicGeometry.DModule.Crystal.Stratification
import Mathlib.Algebra.Polynomial.Basic

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace RT.Witnesses.AlgebraicGeometry.DModule.Crystal.Stratification

variable {X S Y : Scheme.{u}}

/-- The functor of points of `Y ×_S V` over `V`: `(W → V) ↦ {y : W → Y | q ∘ y = t ∘ (W → V)}`,
for `t : V → S`. -/
def pointsOver (q : Y ⟶ S) {V : Scheme.{u}} (t : V ⟶ S) : (Over V)ᵒᵖ ⥤ Type u where
  obj W := {y : W.unop.left ⟶ Y // y ≫ q = W.unop.hom ≫ t}
  map g := ↾fun y => ⟨g.unop.left ≫ y.1,
    by rw [Category.assoc, y.2, ← Category.assoc, Over.w g.unop]⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- `eqToHom` in `Type` is `cast`. -/
theorem types_eqToHom_apply {A B : Type u} (e : A = B) (y : A) :
    ConcreteCategory.hom (eqToHom e) y = cast e y := by
  subst e; rfl

/-- `cast` between subtypes of the same type along equal predicates keeps the value. -/
theorem subtype_cast_val {M : Type u} {p p' : M → Prop} (hp : p = p')
    (e : Subtype p = Subtype p') (y : Subtype p) : (cast e y).1 = y.1 := by
  subst hp; rfl

/-- The composition constraint of `relativeFunctors` is an `eqToIso`. -/
theorem relativeFunctors_mapComp {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) : ∃ e, relativeFunctors.mapComp f g = eqToIso e :=
  ⟨_, Functor.toPseudofunctor'_mapComp _ _ _⟩

/-- The constraint `relativeFunctors.mapComp'` is an `eqToIso`. -/
theorem relativeFunctors_mapComp' {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) :
    ∃ e, relativeFunctors.mapComp' f g fg h = eqToIso e := by
  obtain ⟨e, he⟩ := relativeFunctors_mapComp f g
  exact ⟨_, by rw [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso, he, eqToIso_trans]⟩

/-- Components of an `eqToIso` of functors into presheaves on `Sch/V` are casts. -/
theorem toNatIso_eqToIso_apply {V : Scheme.{u}} {C : Cat.{u + 1, u + 1}}
    {F G : C ⟶ Cat.of ((Over V)ᵒᵖ ⥤ Type u)} (φ : F ≅ G) (e : F = G) (hφ : φ = eqToIso e)
    (P : C) (W : (Over V)ᵒᵖ) (y : (F.toFunctor.obj P).obj W) :
    ConcreteCategory.hom (((Cat.Hom.toNatIso φ).app P).hom.app W) y = cast (by rw [e]) y := by
  subst hφ; subst e; rfl

/-- The composition constraint of `relativeFunctors` does not move a point of `Y ×_S V`. -/
theorem mapComp'_pointsOver_val {V₀ V₁ V₂ : Scheme.{u}} (q : Y ⟶ S) (t : V₂ ⟶ S)
    (a : V₀ ⟶ V₁) (b : V₁ ⟶ V₂) (W : (Over V₀)ᵒᵖ) (y) :
    ((((Cat.Hom.toNatIso (relativeFunctors.mapComp' b.op.toLoc a.op.toLoc (a ≫ b).op.toLoc
      rfl)).app (pointsOver q t)).hom.app W) y).1 = (y.1 : W.unop.left ⟶ Y) := by
  obtain ⟨e, he⟩ := relativeFunctors_mapComp' b.op.toLoc a.op.toLoc (a ≫ b).op.toLoc rfl
  exact (congrArg Subtype.val (toNatIso_eqToIso_apply _ e he _ W y)).trans
    (subtype_cast_val (funext fun x => by simp) _ _)

/-- The same, at a composable pair of `Inf(X/S)`. -/
theorem mapComp'_pointsOver_val' {p : X ⟶ S} (q : Y ⟶ S) {c c' c'' : InfinitesimalThickening p}
    (f : c ⟶ c') (g : c' ⟶ c'') (W : (Over c.ambient)ᵒᵖ) (y) :
    ((((Cat.Hom.toNatIso (relativeFunctors.mapComp'
      ((InfinitesimalThickening.ambientFunctor p).map g).op.toLoc
      ((InfinitesimalThickening.ambientFunctor p).map f).op.toLoc
      ((InfinitesimalThickening.ambientFunctor p).map (f ≫ g)).op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← Functor.map_comp]))).app
        (pointsOver q c''.toS)).hom.app W) y).1 = (y.1 : W.unop.left ⟶ Y) :=
  mapComp'_pointsOver_val q c''.toS f.hom g.hom W y

/-- The crystal of functors of the `S`-scheme `q : Y → S` on `X/S`: `(U ⊂ V) ↦ Y ×_S V`. -/
def pointsCrystal (p : X ⟶ S) (q : Y ⟶ S) : Crystal relativeFunctors.{u} p where
  obj T := pointsOver q T.toS
  iso f := NatIso.ofComponents
    (fun W => Equiv.toIso
      { toFun := fun y => ⟨y.1, y.2.trans
          ((congrArg (_ ≫ ·) f.comm).symm.trans (Category.assoc _ _ _).symm)⟩
        invFun := fun y => ⟨y.1, y.2.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) f.comm))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)
  iso_comp f g fg h := by
    subst h
    refine Iso.ext (NatTrans.ext (funext fun W => ?_))
    ext y
    exact Subtype.ext (mapComp'_pointsOver_val' q f g W _)

/-- `Γ(Spec R) → R`. -/
def gammaSpec (R : CommRingCat.{u}) : AffineScheme.Γ.obj (op (AffineScheme.Spec.obj (op R))) → R :=
  fun k => (Scheme.ΓSpecIso R).hom k

theorem gammaSpec_bijective (R : CommRingCat.{u}) : Function.Bijective (gammaSpec R) :=
  ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv).bijective

theorem gammaSpec_map {R R' : CommRingCat.{u}} (f : R ⟶ R')
    (k : AffineScheme.Γ.obj (op (AffineScheme.Spec.obj (op R)))) :
    gammaSpec R' (AffineScheme.Γ.map (AffineScheme.Spec.map f.op).op k) = f (gammaSpec R k) :=
  congrArg (fun φ => φ.hom k) (Scheme.ΓSpecIso_naturality f)

/-- The affine line `𝔸¹ : S ↦ Γ(S)` as a prestack. -/
def affineLine : AffineScheme.{u}ᵒᵖ ⥤ Type u := AffineScheme.Γ ⋙ forget CommRingCat

/-- `Y∇ = X_dR × 𝔸¹`: `S ↦ X(S_red) × Γ(S)`. -/
def horizontalLine (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := ((Prestack.deRham (Type u)).obj X).obj S × affineLine.obj S
  map f := ↾fun x => (((Prestack.deRham (Type u)).obj X).map f x.1, affineLine.map f x.2)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- The projection `X_dR × 𝔸¹ → X_dR`. -/
def horizontalLineFst (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    horizontalLine X ⟶ (Prestack.deRham (Type u)).obj X where
  app _ := ↾Prod.fst

/-- The constant crystal of prestacks with fibre `𝔸¹` over `X`: `Y∇ = X_dR × 𝔸¹ → X_dR`, whose
D-prestack is `X ×_{X_dR} (X_dR × 𝔸¹) = X × 𝔸¹`. -/
def constLine (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : DPrestack X where
  horizontal := horizontalLine X
  toDeRham := horizontalLineFst X
  isDisjointUnionLocal := by
    refine ⟨⟨fun a b h => ?_, fun a => ⟨(a, (0 : AffineScheme.Γ.obj _)), rfl⟩⟩,
      fun R₁ R₂ z y₁ y₂ h₁ h₂ => ?_⟩
    · have : Subsingleton (AffineScheme.Γ.obj
          (op (AffineScheme.Spec.obj (op (CommRingCat.of PUnit.{u + 1}))))) :=
        (gammaSpec_bijective _).1.subsingleton
      exact Prod.ext h (@Subsingleton.elim _ this _ _)
    · obtain ⟨k, hk⟩ := (gammaSpec_bijective (.of (R₁ × R₂))).2
        (gammaSpec R₁ y₁.2, gammaSpec R₂ y₂.2)
      refine ⟨(z, k), ⟨rfl, Prod.ext h₁ ?_, Prod.ext h₂ ?_⟩, ?_⟩
      · refine (gammaSpec_bijective R₁).1 ((gammaSpec_map _ k).trans ?_)
        exact congrArg Prod.fst hk
      · refine (gammaSpec_bijective R₂).1 ((gammaSpec_map _ k).trans ?_)
        exact congrArg Prod.snd hk
      · rintro ⟨z', k'⟩ ⟨hz, hy₁, hy₂⟩
        refine Prod.ext hz ((gammaSpec_bijective _).1 (hk.symm ▸ Prod.ext ?_ ?_))
        · exact (gammaSpec_map _ k').symm.trans (congrArg (fun x => gammaSpec R₁ x.2) hy₁)
        · exact (gammaSpec_map _ k').symm.trans (congrArg (fun x => gammaSpec R₂ x.2) hy₂)

/-- The crystal of functors on `Spec ℤ / Spec ℤ` of the affine line `𝔸¹_ℤ = Spec ℤ[t]`:
`(U ⊂ V) ↦ 𝔸¹_V`, i.e. `(W → V) ↦ Hom(W, 𝔸¹_ℤ) = Γ(W)`. -/
def affineLineCrystal :
    CrystalAlong relativeFunctors.{0}
      (InfinitesimalThickening.ambientFunctor (𝟙 (Spec (CommRingCat.of ℤ)))) :=
  pointsCrystal (𝟙 (Spec (CommRingCat.of ℤ)))
    (Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ)))

/-- The constant crystal of prestacks over `𝔸¹` with fibre `𝔸¹`: `Y∇ = 𝔸¹_dR × 𝔸¹ → 𝔸¹_dR`, whose
D-prestack is `𝔸¹ × 𝔸¹ → 𝔸¹`. -/
def affineLineDPrestack : DPrestack affineLine.{0} := constLine affineLine

end RT.Witnesses.AlgebraicGeometry.DModule.Crystal.Stratification
