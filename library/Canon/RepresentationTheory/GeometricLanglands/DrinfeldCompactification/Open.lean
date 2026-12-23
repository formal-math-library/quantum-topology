import Canon.AlgebraicGeometry.Stack.BunG.GenericReduction
import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
import Canon.AlgebraicGeometry.Stack.BunG.Parabolic
import Canon.AlgebraicGeometry.Group.Action.HyperbolicRestriction

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S)

section Compactification

variable {𝒢 ℳ : Over X} [GrpObj 𝒢] [GrpObj ℳ]

/-- The action `g · (f, h) = (g f, h)` of `𝒢` on `F ×_W V`, for a `𝒢`-torsor `F → W`.
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
def Scheme.Torsor.smulPullback {W V : Over X} (F : Scheme.Torsor 𝒢 W) (h : V ⟶ W) :
    𝒢 ⊗ pullback F.proj h ⟶ pullback F.proj h :=
  pullback.lift ((𝒢 ◁ pullback.fst F.proj h) ≫ ModObj.smul (M := 𝒢) (X := F.tot))
    (snd 𝒢 _ ≫ pullback.snd F.proj h) (by
      rw [Category.assoc, F.smul_proj, ← Category.assoc, whiskerLeft_snd, Category.assoc,
        pullback.condition, Category.assoc])

variable (𝒢 ℳ) (𝒴 : Over X) [ModObj 𝒢 𝒴] [ModObj ℳ 𝒴] {Y : Over X} (o : Y ⟶ 𝒴)
  [IsOpenImmersion o.left]

/-- A generalized reduction on `W` (over `π : W → B`): torsors `F_G`, `F_M` on `W` and a `G`- and
`M`-equivariant `σ : F_G ×_W F_M → 𝒴` with `σ⁻¹(Y)` dense in every fibre of `F_G ×_W F_M → B`
(so it meets every irreducible component of every fibre: `σ` is generically in `Y`).
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
structure GeneralizedReduction (W : Over X) {B : Scheme.{u}} (π : W.left ⟶ B) where
  /-- `F_G`. -/ bunG : Scheme.Torsor 𝒢 W
  /-- `F_M`. -/ bunM : Scheme.Torsor ℳ W
  /-- `σ`. -/ sec : pullback bunG.proj bunM.proj ⟶ 𝒴
  smul_sec_G : bunG.smulPullback bunM.proj ≫ sec = (𝒢 ◁ sec) ≫ ModObj.smul (M := 𝒢) (X := 𝒴)
  smul_sec_M : bunM.smulPullback bunG.proj ≫ (pullbackSymmetry _ _).hom ≫ sec =
    (ℳ ◁ ((pullbackSymmetry _ _).hom ≫ sec)) ≫ ModObj.smul (M := ℳ) (X := 𝒴)
  generic (t : B) : Dense {z : {z : (pullback bunG.proj bunM.proj).left //
      π ((pullback.fst bunG.proj bunM.proj ≫ bunG.proj).left z) = t} |
    sec.left z.1 ∈ Set.range o.left}

/-- Drinfeld's compactification `Bun~_{P^-}(T)` (`𝒴 = \overline{G/U(P^-)}`, `Y = G/U(P^-)`):
a generalized `P^-`-reduction on `X_T`, generic on every fibre of `X_T → T`.
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
structure DrinfeldCompactification where
  /-- The test scheme `T`. -/ base : Over S
  /-- The generalized reduction. -/
  red : GeneralizedReduction 𝒢 ℳ 𝒴 o ((Over.pullback p).obj base) (pullback.fst base.hom p)

variable {p 𝒢 ℳ 𝒴 o}

/-- A morphism of `Bun~_{P^-}` over `f : T' → T`: morphisms of `Bun_G` and of `Bun_M` over the
same `f` (cartesian equivariant `F'_G → F_G`, `F'_M → F_M` over `X_{T'} → X_T`) carrying `σ'`
to `σ`.
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
@[ext]
structure DrinfeldCompactification.Hom (a b : DrinfeldCompactification p 𝒢 ℳ 𝒴 o) where
  /-- `f : T' → T`. -/ base : a.base ⟶ b.base
  /-- `F'_G → F_G`. -/ bunG : a.red.bunG.tot ⟶ b.red.bunG.tot
  [isModHom_bunG : IsModHom 𝒢 bunG]
  isPullback_bunG :
    IsPullback bunG a.red.bunG.proj b.red.bunG.proj ((Over.pullback p).map base)
  /-- `F'_M → F_M`. -/ bunM : a.red.bunM.tot ⟶ b.red.bunM.tot
  [isModHom_bunM : IsModHom ℳ bunM]
  isPullback_bunM :
    IsPullback bunM a.red.bunM.proj b.red.bunM.proj ((Over.pullback p).map base)
  sec_comm : pullback.map _ _ _ _ bunG bunM ((Over.pullback p).map base)
    isPullback_bunG.w.symm isPullback_bunM.w.symm ≫ b.red.sec = a.red.sec
attribute [instance] DrinfeldCompactification.Hom.isModHom_bunG
  DrinfeldCompactification.Hom.isModHom_bunM

/-- `Bun~_{P^-}` as a category (fibred in groupoids over `Sch/S`).
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
instance : Category (DrinfeldCompactification p 𝒢 ℳ 𝒴 o) where
  Hom := DrinfeldCompactification.Hom
  id a :=
    { base := 𝟙 _, bunG := 𝟙 _, bunM := 𝟙 _
      isPullback_bunG := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      isPullback_bunM := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      sec_comm := by
        refine (congrArg (· ≫ a.red.sec) ?_).trans (Category.id_comp _)
        apply pullback.hom_ext
        · simp only [pullback.map, Category.id_comp]
          erw [pullback.lift_fst, Category.comp_id]
        · simp only [pullback.map, Category.id_comp]
          erw [pullback.lift_snd, Category.comp_id] }
  comp f g :=
    { base := f.base ≫ g.base, bunG := f.bunG ≫ g.bunG, bunM := f.bunM ≫ g.bunM
      isPullback_bunG := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_bunG.paste_horiz g.isPullback_bunG
      isPullback_bunM := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_bunM.paste_horiz g.isPullback_bunM
      sec_comm := by
        rw [← f.sec_comm, ← g.sec_comm]
        refine Eq.trans ?_ (Category.assoc _ _ _)
        congr 1
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc]
          erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
        · simp only [pullback.map, Category.assoc]
          erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc] }
  id_comp f := DrinfeldCompactification.Hom.ext (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _)
  comp_id f := DrinfeldCompactification.Hom.ext (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _)
  assoc f g h := DrinfeldCompactification.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _)

/-- `p̃ : Bun~_{P^-} → Bun_G`, `(F_G, F_M, σ) ↦ F_G`.
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
def DrinfeldCompactification.toBunG : DrinfeldCompactification p 𝒢 ℳ 𝒴 o ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.red.bunG⟩
  map f :=
    { base := Hom.base f, tot := Hom.bunG f, isPullback := Hom.isPullback_bunG f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `q̃ : Bun~_{P^-} → Bun_M`, `(F_G, F_M, σ) ↦ F_M`.
See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
def DrinfeldCompactification.toBunM : DrinfeldCompactification p 𝒢 ℳ 𝒴 o ⥤ Bun p ℳ where
  obj a := ⟨a.base, a.red.bunM⟩
  map f :=
    { base := Hom.base f, tot := Hom.bunM f, isPullback := Hom.isPullback_bunM f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- See more: glc-iii-parabolic-induction, §9.1.1.
Catalogue: rt-con-drinfeld-compactification. -/
def DrinfeldCompactification.nondegenerateLocus : Set (DrinfeldCompactification p 𝒢 ℳ 𝒴 o) :=
  {a | ∀ z, a.red.sec.left z ∈ Set.range o.left}

variable (p 𝒢 𝒴 o) in
/-- `Bun_B = Bun~_B = Bun̄_B` (`M = T` abelian, `𝒴 = \overline{G/N}`), proper over `Bun_G`: the
`B`-case of Drinfeld's compactification, degenerate points included.
See more: gaitsgory-outline-gl2, Remark 5.1.4 and §5.1.5.
Catalogue: rt-con-drinfeld-compactification-moduli-b-bundles. -/
abbrev BorelCompactification (𝒯 : Over X) [GrpObj 𝒯] [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴] : Type (u + 1) :=
  DrinfeldCompactification p 𝒢 𝒯 𝒴 o

variable (p) in
/-- The graph `Γ_x : T → X_T = T ×_S X` of a `T`-point `x` of `X`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
def graphPoint {T : Over S} (x : T ⟶ Over.mk p) : T.left ⟶ pullback T.hom p :=
  pullback.lift (𝟙 _) x.left (by simpa using (Over.w x).symm)

variable (p 𝒢 ℳ 𝒴 o) in
/-- `Bun~_{P^-,Ran}(T)`: `x ∈ Ran(T)`, `F_G`, `F_M` on `X_T` and a generalized reduction of
`(F_G|_W, F_M|_W)` on `W = X_T ∖ ⋃ Γ_{x_i}` (poles at `x` allowed).
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
structure DrinfeldCompactification.Polar where
  /-- `T`. -/ base : Over S
  /-- `x ∈ Ran(T)`. -/ pts : Finset (base ⟶ Over.mk p)
  pts_nonempty : pts.Nonempty
  /-- `F_G`. -/ bunG : Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- `F_M`. -/ bunM : Scheme.Torsor ℳ ((Over.pullback p).obj base)
  /-- `W`. -/ dom : Over X
  /-- `W ↪ X_T`. -/ incl : dom ⟶ (Over.pullback p).obj base
  isOpenImmersion : IsOpenImmersion incl.left
  range_incl : Set.range incl.left = (⋃ x ∈ pts, Set.range (graphPoint p x))ᶜ
  /-- The reduction on `W`. -/
  red : GeneralizedReduction 𝒢 ℳ 𝒴 o dom (incl.left ≫ pullback.fst base.hom p)
  /-- `F_G|_W → F_G`. -/ resG : red.bunG.tot ⟶ bunG.tot
  [isModHom_resG : IsModHom 𝒢 resG]
  isPullback_resG : IsPullback resG red.bunG.proj bunG.proj incl
  /-- `F_M|_W → F_M`. -/ resM : red.bunM.tot ⟶ bunM.tot
  [isModHom_resM : IsModHom ℳ resM]
  isPullback_resM : IsPullback resM red.bunM.proj bunM.proj incl

namespace DrinfeldCompactification.Polar

/-- A morphism of `Bun~_{P^-,Ran}` over `f : T' → T`: `x' = f^*x` in `Ran`, morphisms of `Bun_G`
and `Bun_M` over `f`, the induced `W' → W`, and maps of the restrictions to `W'`, `W` compatible
with `F|_W → F` and carrying `σ'` to `σ`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
@[ext]
structure Hom (a b : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o) where
  /-- `f : T' → T`. -/ base : a.base ⟶ b.base
  mem_pts (x : a.base ⟶ Over.mk p) : x ∈ a.pts ↔ ∃ y ∈ b.pts, base ≫ y = x
  /-- `F'_G → F_G`. -/ bunG : a.bunG.tot ⟶ b.bunG.tot
  [isModHom_bunG : IsModHom 𝒢 bunG]
  isPullback_bunG : IsPullback bunG a.bunG.proj b.bunG.proj ((Over.pullback p).map base)
  /-- `F'_M → F_M`. -/ bunM : a.bunM.tot ⟶ b.bunM.tot
  [isModHom_bunM : IsModHom ℳ bunM]
  isPullback_bunM : IsPullback bunM a.bunM.proj b.bunM.proj ((Over.pullback p).map base)
  /-- `W' → W`. -/ dom : a.dom ⟶ b.dom
  dom_incl : dom ≫ b.incl = a.incl ≫ (Over.pullback p).map base
  /-- `F'_G|_{W'} → F_G|_W`. -/ redG : a.red.bunG.tot ⟶ b.red.bunG.tot
  redG_proj : a.red.bunG.proj ≫ dom = redG ≫ b.red.bunG.proj
  resG_comm : redG ≫ b.resG = a.resG ≫ bunG
  /-- `F'_M|_{W'} → F_M|_W`. -/ redM : a.red.bunM.tot ⟶ b.red.bunM.tot
  redM_proj : a.red.bunM.proj ≫ dom = redM ≫ b.red.bunM.proj
  resM_comm : redM ≫ b.resM = a.resM ≫ bunM
  sec_comm : pullback.map _ _ _ _ redG redM dom redG_proj redM_proj ≫ b.red.sec = a.red.sec
attribute [instance] Hom.isModHom_bunG Hom.isModHom_bunM

/-- `Bun~_{P^-,Ran}` as a category (fibred in groupoids over `Sch/S`, and over `Ran`).
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
instance : Category (DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o) where
  Hom := Hom
  id a :=
    { base := 𝟙 _
      mem_pts := fun x ↦ ⟨fun h ↦ ⟨x, h, Category.id_comp x⟩, fun ⟨y, hy, e⟩ ↦ by
        rw [Category.id_comp] at e; exact e ▸ hy⟩
      bunG := 𝟙 _, bunM := 𝟙 _
      isPullback_bunG := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      isPullback_bunM := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      dom := 𝟙 _
      dom_incl := by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      redG := 𝟙 _, redG_proj := by rw [Category.comp_id, Category.id_comp]
      resG_comm := by rw [Category.comp_id, Category.id_comp]
      redM := 𝟙 _, redM_proj := by rw [Category.comp_id, Category.id_comp]
      resM_comm := by rw [Category.comp_id, Category.id_comp]
      sec_comm := by
        refine (congrArg (· ≫ a.red.sec) ?_).trans (Category.id_comp _)
        apply pullback.hom_ext
        · simp only [pullback.map, Category.id_comp]
          erw [pullback.lift_fst, Category.comp_id]
        · simp only [pullback.map, Category.id_comp]
          erw [pullback.lift_snd, Category.comp_id] }
  comp f g :=
    { base := f.base ≫ g.base
      mem_pts := fun x ↦ by
        rw [f.mem_pts]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨z, hz, rfl⟩ := (g.mem_pts y).1 hy
          exact ⟨z, hz, Category.assoc _ _ _⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨g.base ≫ z, (g.mem_pts _).2 ⟨z, hz, rfl⟩, (Category.assoc _ _ _).symm⟩
      bunG := f.bunG ≫ g.bunG, bunM := f.bunM ≫ g.bunM
      isPullback_bunG := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_bunG.paste_horiz g.isPullback_bunG
      isPullback_bunM := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_bunM.paste_horiz g.isPullback_bunM
      dom := f.dom ≫ g.dom
      dom_incl := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc, g.dom_incl, ← Category.assoc,
          f.dom_incl, Category.assoc]
      redG := f.redG ≫ g.redG
      redG_proj := by
        rw [← Category.assoc, f.redG_proj, Category.assoc, g.redG_proj, Category.assoc]
      resG_comm := by
        rw [Category.assoc, g.resG_comm, ← Category.assoc, f.resG_comm, Category.assoc]
      redM := f.redM ≫ g.redM
      redM_proj := by
        rw [← Category.assoc, f.redM_proj, Category.assoc, g.redM_proj, Category.assoc]
      resM_comm := by
        rw [Category.assoc, g.resM_comm, ← Category.assoc, f.resM_comm, Category.assoc]
      sec_comm := by
        rw [← f.sec_comm, ← g.sec_comm]
        refine Eq.trans ?_ (Category.assoc _ _ _)
        congr 1
        apply pullback.hom_ext
        · simp only [pullback.map, Category.assoc]
          erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
        · simp only [pullback.map, Category.assoc]
          erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc] }
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- `p̃^- : Bun~_{P^-,Ran} → Bun_G`, `(x, F_G, F_M, σ) ↦ F_G`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
def toBunG : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.bunG⟩
  map f := { base := Hom.base f, tot := Hom.bunG f, isPullback := Hom.isPullback_bunG f }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `q̃^- : Bun~_{P^-,Ran} → Bun_M`, `(x, F_G, F_M, σ) ↦ F_M`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
def toBunM : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o ⥤ Bun p ℳ where
  obj a := ⟨a.base, a.bunM⟩
  map f := { base := Hom.base f, tot := Hom.bunM f, isPullback := Hom.isPullback_bunM f }
  map_id _ := rfl
  map_comp _ _ := rfl

end DrinfeldCompactification.Polar

variable (p 𝒢 ℳ 𝒴 o) in
/-- `Bun~_{P^-,Z}(T) = (Bun~_{P^-,Ran} ×_Ran Z)(T)` for `φ : Z → Ran`; `p̃^-_Z`, `q̃^-_Z` are
`(point.bunG, z)`, `(point.bunM, z)`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
structure DrinfeldCompactification.PolarOver (Z : Over S → Type*)
    (φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)) where
  /-- The point of `Bun~_{P^-,Ran}`. -/ point : DrinfeldCompactification.Polar p 𝒢 ℳ 𝒴 o
  /-- The point of `Z`. -/ z : Z point.base
  pts_eq : φ _ z = point.pts

section PolarOver

variable {Z : Over S → Type*} {φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)}

/-- `p̃^-_Z : Bun~_{P^-,Z} → Bun_G × Z`, `(point, z) ↦ (p̃^-(point), z)`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
def DrinfeldCompactification.PolarOver.toBunGProd
    (a : DrinfeldCompactification.PolarOver p 𝒢 ℳ 𝒴 o Z φ) : Σ b : Bun p 𝒢, Z b.base :=
  ⟨DrinfeldCompactification.Polar.toBunG.obj a.point, a.z⟩

/-- `q̃^-_Z : Bun~_{P^-,Z} → Bun_M × Z`, `(point, z) ↦ (q̃^-(point), z)`.
See more: glc-iii-parabolic-induction, §9.1.2, eq. (9.1).
Catalogue: rt-con-polar-version-drinfeld-s-compactification. -/
def DrinfeldCompactification.PolarOver.toBunMProd
    (a : DrinfeldCompactification.PolarOver p 𝒢 ℳ 𝒴 o Z φ) : Σ b : Bun p ℳ, Z b.base :=
  ⟨DrinfeldCompactification.Polar.toBunM.obj a.point, a.z⟩

end PolarOver

variable (p 𝒢 𝒴 o) in
/-- `Bun_{N,ρ(ω_X),Ran}(T)` (`𝒴 = \overline{G/N}`, `Y = G/N`, `M = T`): a polar point whose
`T`-bundle is `ρ(ω_X)` pulled back to `X_T` and whose reduction is an honest `N`-reduction on
`X_T ∖ ⋃ Γ_{x_i}`. The version over `Z → Ran` is `BunNTwistedPolar.PolarOver`.
See more: glc-iii-parabolic-induction, §10.2.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
structure BunNTwistedPolar (𝒯 : Over X) [GrpObj 𝒯] [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴]
    (ρω : Scheme.Torsor 𝒯 (Over.mk (𝟙 X))) extends DrinfeldCompactification.Polar p 𝒢 𝒯 𝒴 o where
  /-- `F_T ≅ ρ(ω_X)|_{X_T}`. -/ toRho : bunM.tot ⟶ ρω.tot
  [isModHom_toRho : IsModHom 𝒯 toRho]
  isPullback_toRho :
    IsPullback toRho bunM.proj ρω.proj (Over.homMk ((Over.pullback p).obj base).hom)
  nondegenerate (z : (pullback red.bunG.proj red.bunM.proj).left) :
    red.sec.left z ∈ Set.range o.left

variable (p 𝒢 𝒴 o) in
/-- `Bun_{N,ρ(ω_X),Z}(T) = (Bun_{N,ρ(ω_X),Ran} ×_Ran Z)(T)` for `φ : Z → Ran`: a point of
`Bun_{N,ρ(ω_X),Ran}` with `z ∈ Z(T)` over its `x`.
See more: glc-iii-parabolic-induction, §10.2.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
structure BunNTwistedPolar.PolarOver (𝒯 : Over X) [GrpObj 𝒯] [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴]
    (ρω : Scheme.Torsor 𝒯 (Over.mk (𝟙 X))) (Z : Over S → Type*)
    (φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)) where
  /-- The point of `Bun_{N,ρ(ω_X),Ran}`. -/ point : BunNTwistedPolar p 𝒢 𝒴 o 𝒯 ρω
  /-- The point of `Z`. -/ z : Z point.base
  pts_eq : φ _ z = point.pts

section Twisted

variable {𝒯 : Over X} [GrpObj 𝒯] [IsCommMonObj 𝒯] [ModObj 𝒯 𝒴]
  {ρω : Scheme.Torsor 𝒯 (Over.mk (𝟙 X))} {Z : Over S → Type*}
  {φ : ∀ T, Z T → Finset (T ⟶ Over.mk p)}

/-- `p : Bun_{N,ρ(ω_X),Ran} → Bun_G`, the `G`-bundle of the underlying polar point.
See more: glc-iii-parabolic-induction, §10.2.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
def BunNTwistedPolar.toBunG (a : BunNTwistedPolar p 𝒢 𝒴 o 𝒯 ρω) : Bun p 𝒢 :=
  DrinfeldCompactification.Polar.toBunG.obj a.toPolar

/-- `Bun_{N,ρ(ω_X),Z} → Bun~_{B,Z}`: forget `F_T ≅ ρ(ω_X)|_{X_T}` and non-degeneracy.
See more: glc-iii-parabolic-induction, §10.2.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
def BunNTwistedPolar.PolarOver.toPolarOver (a : BunNTwistedPolar.PolarOver p 𝒢 𝒴 o 𝒯 ρω Z φ) :
    DrinfeldCompactification.PolarOver p 𝒢 𝒯 𝒴 o Z φ :=
  ⟨a.point.toPolar, a.z, a.pts_eq⟩

/-- `p_Z : Bun_{N,ρ(ω_X),Z} → Bun_G × Z`, `(point, z) ↦ (p(point), z)`.
See more: glc-iii-parabolic-induction, §10.2.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bunn-twist. -/
def BunNTwistedPolar.PolarOver.toBunGProd (a : BunNTwistedPolar.PolarOver p 𝒢 𝒴 o 𝒯 ρω Z φ) :
    Σ b : Bun p 𝒢, Z b.base :=
  a.toPolarOver.toBunGProd

end Twisted

end Compactification

section HarderNarasimhan

attribute [local instance] Over.grpObjMkPullbackSnd

variable {R : CommRingCat.{u}} {q : X ⟶ Spec R} {𝒢 ℬ : Over X} [GrpObj 𝒢] [GrpObj ℬ]

/-- `Bun_G^{≤θ}`, `θ ∈ Λ_Q` as `χ ↦ ⟨χ, θ⟩` on dominant characters of `B` (dominance order:
`θ' ≤ θ` iff `⟨χ, θ'⟩ ≤ ⟨χ, θ⟩` for dominant `χ`): families at whose geometric points every
`B`-reduction `F_B` along `i` has `deg χ_*F_B ≤ ⟨χ, θ⟩`, i.e. HN type `≤ θ`; `j^θ` its inclusion.
The degree is the one of a stability datum `D` of `G`, invariant along maps of geometric points.
See more: agkrrv-restricted-variation, §19.1.2, unnumbered.
Catalogue: rt-con-open-substack-bun-g. -/
def Bun.harderNarasimhanLE (i : ℬ ⟶ 𝒢) [IsMonHom i]
    (dominant : Set {χ : ℬ ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) //
      IsMonHom χ}) (D : Bun.StabilityDatum q 𝒢) (θ : {χ : ℬ ⟶ Over.mk
      (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℚ) :
    ObjectProperty (Bun q 𝒢) := fun a ↦
  ∀ (b : Bun q 𝒢) (_ : b ⟶ a), b.base.left.IsGeometricPoint →
    ∀ r : Bun.Induction q i, Nonempty ((⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ b) →
      ∀ χ ∈ dominant, letI := χ.2; ∀ l : Bun.Induction q χ.1,
        Nonempty ((⟨l.base, l.torsor⟩ : Bun q ℬ) ≅ ⟨r.base, r.torsor⟩) →
          (D.deg ⟨l.base, l.induced⟩ : ℚ) ≤ θ χ

end HarderNarasimhan

section Generic

variable {𝒢 ℬ : Over X} [GrpObj 𝒢] [GrpObj ℬ] (i : ℬ ⟶ 𝒢) [IsMonHom i]

/-- A reduction of `F → W` to `ℬ` along `i` on an open `U ↪ W`: a `ℬ`-torsor `E` on `U` and an
`ℬ`-equivariant `E → F` over `U ↪ W` (so `E ×^ℬ 𝒢 ≅ F|_U`).
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
structure Bun.ReductionOn {W : Over X} (F : Scheme.Torsor 𝒢 W) where
  /-- `U`. -/ dom : Over X
  /-- `U ↪ W`. -/ incl : dom ⟶ W
  isOpenImmersion : IsOpenImmersion incl.left
  /-- `E`. -/ torsor : Scheme.Torsor ℬ dom
  /-- `E → F`. -/ map : torsor.tot ⟶ F.tot
  map_proj : map ≫ F.proj = torsor.proj ≫ incl
  smul_map : ModObj.smul (M := ℬ) (X := torsor.tot) ≫ map =
    (i ⊗ₘ map) ≫ ModObj.smul (M := 𝒢) (X := F.tot)

/-- A point `(P_G, U, α, γ)` of `Bun_G^{B-gen}(T)`: `P_G` on `X_T` and a reduction to `B` on an
open `U` dense in every fibre of `X_T → T` (so it meets every irreducible component of every fibre).
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
structure Bun.GenericReduction where
  /-- `T`. -/ base : Over S
  /-- `P_G`. -/ bundle : Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- `(U, α, γ)`. -/ red : Bun.ReductionOn i bundle
  dense (t : base.left) : Dense {w : {w : ((Over.pullback p).obj base).left //
    pullback.fst base.hom p w = t} | w.1 ∈ Set.range red.incl.left}

variable {p i}

/-- `r'` is the restriction of `r` to a smaller open `U' ↪ U`: a cartesian `ℬ`-equivariant
`E' → E` over `U' ↪ U`, compatible with the maps to `F`.
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
def Bun.ReductionOn.Restricts {W : Over X} {F : Scheme.Torsor 𝒢 W} (r r' : Bun.ReductionOn i F) :
    Prop :=
  ∃ (e : r'.dom ⟶ r.dom) (f : r'.torsor.tot ⟶ r.torsor.tot), e ≫ r.incl = r'.incl ∧
    IsModHom ℬ f ∧ IsPullback f r'.torsor.proj r.torsor.proj e ∧ f ≫ r.map = r'.map

/-- The germ relation of `Bun_G^{B-gen}(T)`: `a'` is `a` with `(U, α, γ)` restricted to a smaller
open `U'' ⊆ U` that is still dense in every fibre of `X_T → T`.
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
def Bun.GenericReduction.Restricts (a a' : Bun.GenericReduction p i) : Prop :=
  ∃ (r : Bun.ReductionOn i a.bundle)
    (hr : ∀ t : a.base.left, Dense {w : {w : ((Over.pullback p).obj a.base).left //
      pullback.fst a.base.hom p w = t} | w.1 ∈ Set.range r.incl.left}),
    a.red.Restricts r ∧ a' = ⟨a.base, a.bundle, r, hr⟩

/-- Germ equivalence of `Bun_G^{B-gen}(T)`: the equivalence relation generated by restriction to
smaller opens dense in every fibre (two representatives agreeing on such an open).
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
def Bun.GenericReduction.GermEquiv : Bun.GenericReduction p i → Bun.GenericReduction p i → Prop :=
  Relation.EqvGen Bun.GenericReduction.Restricts

/-- `(a, y) ∈ (Bun_G^{B-gen} × Ran)_good`: `U` can be chosen to contain `y`, i.e. the reduction
extends to an open `U' ⊇ U ∪ ⋃ Γ_{y_i}` (agreeing with it on `U`).
See more: gaitsgory-outline-gl2, §5.4.1, unnumbered.
Catalogue: rt-con-open-substack-good. -/
def Bun.GenericReduction.IsGoodAt (a : Bun.GenericReduction p i)
    (y : Finset (a.base ⟶ Over.mk p)) : Prop :=
  ∃ r : Bun.ReductionOn i a.bundle,
    (∀ x ∈ y, Set.range (graphPoint p x) ⊆ Set.range r.incl.left) ∧
    ∃ (e : a.red.dom ⟶ r.dom) (f : a.red.torsor.tot ⟶ r.torsor.tot), e ≫ r.incl = a.red.incl ∧
      IsModHom ℬ f ∧ IsPullback f a.red.torsor.proj r.torsor.proj e ∧ f ≫ r.map = a.red.map

end Generic

namespace Drinfeld

open Laumon

variable {p} {T : Over S} {ω : X.CharacterLineBundles ℤ} {n m : ℕ} {μ : Fin m → Fin n → ℤ}
  {hμ : ∀ j i, 0 ≤ partialWeight μ j i}

/-- `Q^{μ,x} ⊂ Q̄^{μ,x}`: every `s_i` is a maximal embedding, `κ_i^*` cutting out exactly
`Σ_j c^j_i x_j`, i.e. `Λ^i M_i ≃ Ω^{d_i}(Σ_j c^j_i x_j)`.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-open-substack-q. -/
def DrinfeldQ.Twisted.saturatedLocus (x : Fin m → (T ⟶ Over.mk p)) :
    ObjectProperty (DrinfeldQ.Twisted p T ω n μ hμ x) := fun q ↦
  ∀ i hi hk (V : (family p T).Opens), IsAffineOpen V →
    Submodule.span Γ(family p T, V) (Set.range ((q.kappa i hi hk).app V)) =
      (∏ j, RingHom.ker ((graph p T (x j)).app V).hom ^ (partialWeight μ j i).toNat) •
        (⊤ : Submodule Γ(family p T, V) _)

/-- `Q^μ ⊂ Q̄^μ`: the points whose underlying point of `Q̄^{μ,x}` lies in `Q^{μ,x}`.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-open-substack-q. -/
def DrinfeldQ.Marked.saturatedLocus : ObjectProperty (DrinfeldQ.Marked p T ω n μ hμ) :=
  fun q ↦ DrinfeldQ.Twisted.saturatedLocus q.pts q.point

/-- `Q̃ ⊂ Q`: `s_i` a maximal embedding for `0 < i < n` (`κ_i^*` onto `L_i`), a genuine full flag;
`s_n` may vanish, along `τ(q)`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
Catalogue: rt-con-open-substack-q-q-divisor-map-q-d-q-d. -/
def DrinfeldQ.fullFlagLocus : ObjectProperty (DrinfeldQ p T ω n) := fun q ↦
  ∀ i (hi : 0 < i) (hn : i < n) (V : (family p T).Opens), IsAffineOpen V →
    Submodule.span Γ(family p T, V) (Set.range ((q.kappa i hi hn.le).app V)) = ⊤

/-- `Q^D = τ⁻¹(D)`, `D ∈ X^(d)(T)`: `D` is the divisor of zeros of `s_n` (cuts out `κ_n^*`);
`τ` is given by this graph, `Q̃^D = Q^D ∩ Q̃`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
Catalogue: rt-con-open-substack-q-q-divisor-map-q-d-q-d. -/
def DrinfeldQ.divisorFibre (D : (family p T).IdealSheafData) (hn : 0 < n) :
    ObjectProperty (DrinfeldQ p T ω n) := fun q ↦
  IsCutOut (fun V ↦ Set.range ((q.kappa n hn le_rfl).app V)) D

end Drinfeld

section ZeroSection

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] {U : CommAlgCat.{u} k ⥤ Type u}

/-- `H′ = 𝓗 ∖ ({0}/𝔾_m) × U` in the presentation `𝓗 = H/𝔾_m` of `conicalHypersurface s`
(`V = k^ι`, `s : U → V`): the subfunctor of `H` of the `(φ, u)` with `φ` nowhere zero (its entries
generate `R`); it is stable under the conical `𝔾_m`-action.
See more: arinkin-gaitsgory-singular-support, §H.2.2, unnumbered.
Catalogue: rt-con-open-substack-h-complement-zero-section. -/
def conicalHypersurfaceAwayFromZero (s : U ⟶ vectorSpace ι) :
    Subfunctor (conicalHypersurface s).toFunctor where
  obj R := {x | Ideal.span (Set.range x.1.1) = ⊤}
  map {R R'} f x (h : Ideal.span (Set.range x.1.1) = ⊤) := by
    change Ideal.span (Set.range fun i ↦ f.hom (x.1.1 i)) = ⊤
    rw [show (Set.range fun i ↦ f.hom (x.1.1 i)) = f.hom '' Set.range x.1.1 from
      Set.range_comp _ _, ← Ideal.map_span, h, Ideal.map_top]

end ZeroSection

end AlgebraicGeometry
