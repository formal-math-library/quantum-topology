import Canon.AlgebraicGeometry.Stack.BunG.Pfaffian
import Canon.RepresentationTheory.GeometricLanglands.Oper.Action
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.PicardGroup

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]

/-- The normalized canonical bundle `ω̃ := ω ⊗ π^*(ω₀)^{⊗ -1}`, `ω₀ = x₀^*ω` the fibre of `ω` at
the trivial bundle `x₀` and `π^*` the pullback from the point, so that `x₀^*ω̃` is trivialised.
See more: beilinson-drinfeld-hitchin, (146), §4.0.1.
Catalogue: rt-con-normalized-canonical-bundle-bung-bung. -/
def normalizedDeterminant (π : D ⥤ C) (x₀ : C ⥤ D) (ω : C) [HasRightDual (x₀.obj ω)] : C :=
  ω ⊗ π.obj (x₀.obj ω)ᘁ

/-- Pullback of square roots along monoidal `f^*`, `e : f^*K ≅ K'`: `M ↦ f^*M ⊗ f^*M ≅ f^*K ≅ K'`.
See more: beilinson-drinfeld-hitchin, eq. (210), §4.4.2.
Catalogue: rt-con-functor-lambda0-omega-1-2-1-2-affine-structure. -/
def SquareRoot.pullback (F : D ⥤ C) [F.Monoidal] {K : D} {K' : C} (e : F.obj K ≅ K') :
    SquareRoot K ⥤ SquareRoot K' where
  obj r := ⟨F.obj r.root, Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso r.iso ≪≫ e⟩
  map f := ⟨F.mapIso f.iso, by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp_assoc, f.comm]⟩
  map_id r := SquareRoot.Hom.ext (Iso.ext (F.map_id r.root))
  map_comp f g := SquareRoot.Hom.ext (Iso.ext (F.map_comp f.iso.hom g.iso.hom))

variable {Θ : Type*} [Category Θ]

/-- The pullback `f^*Pf_L` of the Pfaffian line bundle along `f^*`. For `f : Bun_G → Bun_{SO(𝔤)}`
induced by the adjoint representation this is the half-form `λ⁰_L`; for `M2^ → Bun_{SO_n}`, `Pf_L^`.
See more: beilinson-drinfeld-hitchin, §4.4.1, unnumbered.
See more: beilinson-drinfeld-hitchin, §4.3.16, unnumbered.
Catalogue: rt-con-half-form-line-bundle-lambda0-l-bung-via-adjoint-representat.
Catalogue: rt-con-pf-l-wedge-pullback-m2-pfaffian-line-bundle-pf-l-bunson. -/
def pfaffianPullback (f : D ⥤ C) {ν : D} (Pf : Θ ⥤ SquareRoot ν) (L : Θ) : C :=
  f.obj (Pf.obj L).root

/-- The functor (210) `λ⁰ : ω^{1/2}(X) ⥤ ω̃^{1/2}(Bun_G)`, `L ↦ λ⁰_L`, through `e : f^*ν ≅ ω̃`.
See more: beilinson-drinfeld-hitchin, eq. (210), §4.4.2.
Catalogue: rt-con-functor-lambda0-omega-1-2-1-2-affine-structure. -/
def halfFormFunctor (f : D ⥤ C) [f.Monoidal] {ν : D} {ω : C} (Pf : Θ ⥤ SquareRoot ν)
    (e : f.obj ν ≅ ω) : Θ ⥤ SquareRoot ω := Pf ⋙ SquareRoot.pullback f e

/-- The Picard functor `ℓ̃⁰ : μ₂tors(X) ⥤ μ₂tors(Bun_G)`, `E ↦ f^*ℓ^Spin_E`; `λ⁰` is affine for it.
See more: beilinson-drinfeld-hitchin, eq. (210), §4.4.2.
Catalogue: rt-con-functor-lambda0-omega-1-2-1-2-affine-structure. -/
def spinPullback (f : D ⥤ C) [f.Monoidal] {Θ₂ : Type*} [Category Θ₂]
    (ellSpin : Θ₂ ⥤ SquareRoot (𝟙_ D)) : Θ₂ ⥤ SquareRoot (𝟙_ C) :=
  ellSpin ⋙ SquareRoot.pullback f (Functor.Monoidal.εIso f).symm

/-- `M^{⊗ 2n} ≅ (M ⊗ M)^{⊗ n}`, by associators.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def leftTensorPowTwoMul (M : C) : (n : ℕ) → (leftTensorPow M (2 * n) ≅ leftTensorPow (M ⊗ M) n)
  | 0 => Iso.refl _
  | n + 1 => eqToIso (congrArg (leftTensorPow M) (show 2 * (n + 1) = 2 * n + 1 + 1 by omega)) ≪≫
      α_ _ M M ≪≫ whiskerRightIso (leftTensorPowTwoMul M n) (M ⊗ M)

/-- `𝟙^{⊗ n} ≅ 𝟙`, by unitors.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def leftTensorPowUnit : (n : ℕ) → (leftTensorPow (𝟙_ C) n ≅ 𝟙_ C)
  | 0 => Iso.refl _
  | n + 1 => whiskerRightIso (leftTensorPowUnit n) (𝟙_ C) ≪≫ λ_ (𝟙_ C)

/-- The tensor power `e^{⊗ n} : M^{⊗ n} ≅ M'^{⊗ n}` of an isomorphism.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def leftTensorPowIso {M M' : C} (e : M ≅ M') : (n : ℕ) → (leftTensorPow M n ≅ leftTensorPow M' n)
  | 0 => Iso.refl _
  | n + 1 => tensorIso (leftTensorPowIso e n) e

/-- `(X ⊗ Y)^{⊗ n} ≅ X^{⊗ n} ⊗ Y^{⊗ n}`, by the braiding.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def leftTensorPowTensor [BraidedCategory C] (X Y : C) :
    (n : ℕ) → (leftTensorPow (X ⊗ Y) n ≅ leftTensorPow X n ⊗ leftTensorPow Y n)
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 => whiskerRightIso (leftTensorPowTensor X Y n) (X ⊗ Y) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (leftTensorPow X n) ((α_ _ X Y).symm ≪≫
        whiskerRightIso (β_ (leftTensorPow Y n) X) Y ≪≫ α_ X _ Y) ≪≫ (α_ _ X _).symm

/-- The product `ℓ_E · λ⁰_L` of a `μ∞`-torsor `(A, n, A^{⊗ 2n} ≅ 𝟙^{⊗ n})` and a square root
`λ ⊗ λ ≅ ω`: root `A ⊗ λ` at the level `n` of `A`, with the identification
`(A ⊗ λ)^{⊗ 2n} ≅ A^{⊗ 2n} ⊗ (λ ⊗ λ)^{⊗ n} ≅ 𝟙^{⊗ n} ⊗ ω^{⊗ n} ≅ ω^{⊗ n}`.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
def TorsionSquareRoot.mulSquareRoot [BraidedCategory C] {ω : C} (A : TorsionSquareRoot (𝟙_ C))
    (l : SquareRoot ω) : TorsionSquareRoot ω where
  root := A.root ⊗ l.root
  level := A.level
  level_pos := A.level_pos
  iso := leftTensorPowTensor A.root l.root (2 * A.level) ≪≫
    tensorIso A.iso (leftTensorPowTwoMul l.root A.level ≪≫ leftTensorPowIso l.iso A.level) ≪≫
    whiskerRightIso (leftTensorPowUnit A.level) _ ≪≫ λ_ _

end CategoryTheory.MonoidalCategory

/-- The `ℓ`-affine functor (211) `λ : Z tors^θ(X) ⥤ μ∞tors^θ(Bun_G)` with `λ_{E.L} ≅ ℓ_E · λ⁰_L`
in `μ∞tors^θ` (root, level and identification, `TorsionSquareRoot.mulSquareRoot`), and on a
morphism `f : E → E'` with `L` fixed, `λ(f) = ℓ(f) · id_{λ⁰_L}` through these isomorphisms; line
bundles form a symmetric monoidal category, hence the braiding.
See more: beilinson-drinfeld-hitchin, eq. (211), §4.4.3.
Catalogue: rt-con-canonical-ell-affine-functor-lambda-ztors-theta-mu-infinity-. -/
structure CategoryTheory.TorsorTwist.HalfFormFunctor {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {B Θ : Type*} [Category B] (T : TorsorTwist B Θ)
    (ell : B ⥤ TorsionSquareRoot (𝟙_ C)) {ω : C} (lam0 : Θ → SquareRoot ω) where
  /-- The functor `λ`. -/
  toFunctor : T.Obj ⥤ TorsionSquareRoot ω
  /-- `λ_{E.L} ≅ ℓ_E · λ⁰_L` in `μ∞tors^θ`. -/
  objIso (x : T.Obj) : toFunctor.obj x ≅ (ell.obj x.tors).mulSquareRoot (lam0 x.theta)
  /-- `λ(f) = ℓ(f) · id_{λ⁰_L}` on `f : E.L → E'.L` (`L` fixed), through `objIso`. -/
  map_vertical (L : Θ) {E E' : B} (f : E ⟶ E') :
    (toFunctor.map (show (⟨E, L⟩ : T.Obj) ⟶ ⟨E', L⟩ from
        (f ≫ (T.one L).hom.app E' : E ⟶ (T.tw L L).obj E'))).iso.hom ≫
        (objIso ⟨E', L⟩).hom.iso.hom =
      (objIso ⟨E, L⟩).hom.iso.hom ≫ ((ell.map f).iso.hom ▷ (lam0 L).root)

/-- The form `⟨x ⊗ b, y ⊗ b'⟩ = s(b ⊗ b')(x, y)` on `𝔤 ⊗ β^{1/2}`, `s : β^{1/2} ⊗ β^{1/2} → β`,
whose `G → SO(𝔤 ⊗ β^{1/2})` replaces `Ad` in §4.4.1–4.4.3 for the `β^{1/2}`-variant of (211).
See more: beilinson-drinfeld-hitchin, §4.4.5, unnumbered.
Catalogue: rt-con-beta-1-2-twisted-variant-functor-g-simple. -/
noncomputable def LinearMap.BilinForm.ofTensorSquareRoot {k g B : Type*} [CommRing k]
    [AddCommGroup g] [Module k g] [AddCommGroup B] [Module k B]
    (s : TensorProduct k B B →ₗ[k] LinearMap.BilinForm k g) :
    LinearMap.BilinForm k (TensorProduct k g B) :=
  TensorProduct.curry <| TensorProduct.lift (TensorProduct.uncurry (RingHom.id k) g g k).flip ∘ₗ
    TensorProduct.map LinearMap.id s ∘ₗ (TensorProduct.tensorTensorTensorComm k g B g B).toLinearMap

namespace GroupExtension

variable {N E G Γ : Type u} [CommGroup N] [CommGroup E] [Group G] [Group Γ]
  (S : GroupExtension N E G)

/-- (219): a commutative extension `S` of `Z^∨` by `G_m` goes to its set of splittings, with
`Hom(Z^∨, G_m) = Z` acting by `(χ • s)(g) = χ(g) s(g)`.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
instance splittingMulAction : MulAction (G →* N) S.Splitting where
  smul χ s := ⟨S.inl.comp χ * s.toMonoidHom, fun g => show S.rightHom (S.inl (χ g) * s g) = g by
    rw [map_mul, S.rightHom_inl, one_mul, s.rightHom_splitting]⟩
  one_smul s := DFunLike.ext _ _ fun g => show S.inl ((1 : G →* N) g) * s g = s g by
    rw [MonoidHom.one_apply, map_one, one_mul]
  mul_smul χ χ' s := DFunLike.ext _ _ fun g => show S.inl ((χ * χ') g) * s g =
    S.inl (χ g) * (S.inl (χ' g) * s g) by rw [MonoidHom.mul_apply, map_mul, mul_assoc]

/-- The functor from extensions of `Z^∨` by `G_m` to central extensions of `G(K)` induced by the
coboundary (214) `δ : G(K) → Z^∨`: the pullback `Γ ×_G E`; (218) is this after (219)⁻¹.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
def pullback (δ : Γ →* G) : CentralGroupExtension N Γ where
  carrier := (δ.comp (MonoidHom.fst Γ E)).eqLocus (S.rightHom.comp (MonoidHom.snd Γ E))
  ext :=
    { inl := ((MonoidHom.inr Γ E).comp S.inl).codRestrict _ fun n =>
        show δ 1 = S.rightHom (S.inl n) by rw [map_one, S.rightHom_inl]
      rightHom := (MonoidHom.fst Γ E).comp (Subgroup.subtype _)
      inl_injective := fun n n' h => S.inl_injective (congrArg (fun x => x.1.2) h)
      range_inl_eq_ker_rightHom := by
        ext ⟨⟨γ, e⟩, h⟩
        refine ⟨fun ⟨n, hn⟩ => by rw [MonoidHom.mem_ker, ← hn]; rfl, fun hγ => ?_⟩
        obtain rfl : γ = 1 := hγ
        obtain ⟨n, hn⟩ : e ∈ S.inl.range := S.range_inl_eq_ker_rightHom ▸
          (show S.rightHom e = 1 from (show δ 1 = S.rightHom e from h) ▸ map_one δ)
        exact ⟨n, Subtype.ext (Prod.ext rfl hn)⟩
      rightHom_surjective := fun γ => (S.rightHom_surjective (δ γ)).elim fun e he =>
        ⟨⟨(γ, e), he.symm⟩, rfl⟩ }
  inl_mem_center n := Subgroup.mem_center_iff.2 fun x => Subtype.ext <| Prod.ext
    (show x.1.1 * 1 = 1 * x.1.1 by rw [mul_one, one_mul]) (mul_comm x.1.2 (S.inl n))

section ContractedProduct

variable (N G : Type u) [CommGroup N] [CommGroup G]

/-- `χ ⋆ (n, g) = (n χ(g), g)`: `Hom(Z^∨, G_m)` acting on the split extension `G_m × Z^∨` by
automorphisms.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
def homTwist (χ : G →* N) : N × G →* N × G :=
  (MonoidHom.fst N G * χ.comp (MonoidHom.snd N G)).prod (MonoidHom.snd N G)

/-- (219)⁻¹ on objects, as a group: the contracted product `T ×^{Hom(G, N)} (N × G)` of a
`Hom(G, N)`-torsor `T`, realised as the maps `f : T → N × G` with `f(χ • t) = χ⁻¹ ⋆ f(t)`
(`[t, x] ↦ (f with f(t) = x)`), multiplied pointwise (`⋆` is by automorphisms).
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
def contractedProduct (T : Type u) [MulAction (G →* N) T] : Subgroup (T → N × G) where
  carrier := {f | ∀ (χ : G →* N) t, f (χ • t) = homTwist N G χ⁻¹ (f t)}
  one_mem' χ t := (map_one (homTwist N G χ⁻¹)).symm
  mul_mem' {f f'} hf hf' χ t := by
    simp only [Set.mem_ofPred_eq, Pi.mul_apply] at hf hf' ⊢
    rw [hf, hf', map_mul]
  inv_mem' {f} hf χ t := by
    simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hf ⊢
    rw [hf, map_inv]

variable {N G} {T : Type u} [MulAction (G →* N) T] (hT : ∀ t t' : T, ∃! χ : G →* N, χ • t = t')

/-- The class `[t, x] ∈ T ×^{Hom(G, N)} (N × G)`: the map `t' ↦ χ⁻¹ ⋆ x` for `χ • t = t'`.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
noncomputable def contractedProductMk (t : T) : N × G →* contractedProduct N G T :=
  (MonoidHom.pi fun t' => homTwist N G (hT t t').exists.choose⁻¹).codRestrict _ fun x χ t' => by
    have e : (hT t (χ • t')).exists.choose = χ * (hT t t').exists.choose :=
      (hT t (χ • t')).unique (hT t (χ • t')).exists.choose_spec
        (by rw [mul_smul, (hT t t').exists.choose_spec])
    show homTwist N G (hT t (χ • t')).exists.choose⁻¹ x =
      homTwist N G χ⁻¹ (homTwist N G (hT t t').exists.choose⁻¹ x)
    rw [e]
    refine Prod.ext ?_ rfl
    simp only [homTwist, MonoidHom.prod_apply, MonoidHom.mul_apply, MonoidHom.coe_fst,
      MonoidHom.coe_snd, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inv_apply]
    rw [mul_inv, ← mul_assoc]
    exact mul_right_comm _ _ _

/-- (219)⁻¹ on objects: the commutative extension `N → T ×^{Hom(G, N)} (N × G) → G` of a
`Hom(G, N)`-torsor `T`, `n ↦ [t, (n, 1)]`, `[t, (n, g)] ↦ g`.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
noncomputable def ofTorsor [Nonempty T] : GroupExtension N (contractedProduct N G T) G where
  inl := ((Pi.constMonoidHom T (N × G)).comp (MonoidHom.inl N G)).codRestrict _ fun n χ _ =>
    Prod.ext (show n = n * χ⁻¹ 1 by rw [map_one, mul_one]) rfl
  rightHom := (MonoidHom.snd N G).comp
    ((Pi.evalMonoidHom _ (Classical.arbitrary T)).comp (contractedProduct N G T).subtype)
  inl_injective n n' h :=
    congrArg (fun f : contractedProduct N G T => (f.1 (Classical.arbitrary T)).1) h
  range_inl_eq_ker_rightHom := by
    ext f
    refine ⟨fun ⟨n, hn⟩ => by rw [MonoidHom.mem_ker, ← hn]; rfl, fun hf => ?_⟩
    have hf : (f.1 (Classical.arbitrary T)).2 = 1 := hf
    refine ⟨(f.1 (Classical.arbitrary T)).1, Subtype.ext (funext fun t => ?_)⟩
    obtain ⟨χ, hχ, -⟩ := hT (Classical.arbitrary T) t
    rw [← hχ, f.2 χ]
    exact Prod.ext (show (f.1 (Classical.arbitrary T)).1 =
      (f.1 (Classical.arbitrary T)).1 * χ⁻¹ (f.1 (Classical.arbitrary T)).2 by
        rw [hf, map_one, mul_one]) hf.symm
  rightHom_surjective g := ⟨contractedProductMk hT (Classical.arbitrary T) (1, g), rfl⟩

/-- (218) `E ↦ G(K)_E`: `(219)⁻¹` followed by the pullback along the coboundary (214)
`δ : G(K) → Z^∨`.
See more: beilinson-drinfeld-hitchin, §4.4.9, Remarks (i)-(ii), eq. (218)-(219).
Catalogue: rt-con-picard-functor-explicit-description-via-affineness. -/
noncomputable def picardExtension [Nonempty T] {Γ : Type u} [Group Γ] (δ : Γ →* G) :
    CentralGroupExtension N Γ :=
  (ofTorsor hT).pullback δ

end ContractedProduct

end GroupExtension

namespace AlgebraicGeometry

/-- `G(O_S) × G(A_S)` acting on `G(K_S)` by `(o, a) • g = o g a⁻¹`: its action groupoid is `Bun_G`.
See more: beilinson-drinfeld-hitchin, (161), §4.1.9, Remark.
Catalogue: rt-con-morphism-bung-s-h-1-e-pullback. -/
abbrev uniformizationAction {Γ O A : Type*} [Group Γ] [Group O] [Group A] (ι : O →* Γ)
    (j : A →* Γ) : MulAction (O × A) Γ where
  smul p g := ι p.1 * g * (j p.2)⁻¹
  one_smul g := show ι 1 * g * (j 1)⁻¹ = g by rw [map_one, map_one, inv_one, one_mul, mul_one]
  mul_smul p q g := show ι (p.1 * q.1) * g * (j (p.2 * q.2))⁻¹ =
      ι p.1 * (ι q.1 * g * (j q.2)⁻¹) * (j p.2)⁻¹ by simp only [map_mul, mul_inv_rev, mul_assoc]

/-- The morphism (161) `Bun_G = G(O_S)\G(K_S)/G(A_S) → Π^S/H¹(X∖S, Π(1))`, `g ↦ φ(g)`,
`(o, a) ↦ ψ(a)⁻¹`, for the coboundary `φ` (trivial on `G(O_S)`), `ρ : H¹ → Π^S`, `φ|_{G(A_S)} = ρψ`.
See more: beilinson-drinfeld-hitchin, (161), §4.1.9, Remark.
Catalogue: rt-con-morphism-bung-s-h-1-e-pullback. -/
def bunGToCoboundaryQuotient {Γ O A P H : Type*} [Group Γ] [Group O] [Group A] [CommGroup P]
    [CommGroup H] (ι : O →* Γ) (j : A →* Γ) (φ : Γ →* P) (ψ : A →* H) (ρ : H →* P)
    (hι : ∀ o, φ (ι o) = 1) (hj : ∀ a, φ (j a) = ρ (ψ a)) :
    @ActionCategory (O × A) _ Γ (uniformizationAction ι j) ⥤
      @ActionCategory H _ P (MulAction.compHom P ρ) :=
  letI := uniformizationAction ι j; letI := MulAction.compHom P ρ
  { obj x := ActionCategory.objEquiv H P (φ x.back)
    map {x y} f := ⟨(ψ (f.1 : O × A).2)⁻¹, by
      obtain ⟨⟨o, a⟩, hf⟩ := f
      change ι o * x.back * (j a)⁻¹ = y.back at hf
      change ρ (ψ a)⁻¹ * φ x.back = φ y.back
      simp only [← hf, map_mul, map_inv, hι, hj, one_mul, mul_comm]⟩
    map_id x := Subtype.ext (show (ψ (1 : O × A).2)⁻¹ = 1 by rw [Prod.snd_one, map_one, inv_one])
    map_comp f g := by
      obtain ⟨⟨o, a⟩, hf⟩ := f; obtain ⟨⟨o', a'⟩, hg⟩ := g
      exact Subtype.ext (show (ψ (a' * a))⁻¹ = (ψ a')⁻¹ * (ψ a)⁻¹ by
        rw [map_mul, mul_inv_rev, mul_comm]) }

/-- The quotient `Bun_{G,S} → Bun_G` on action groupoids: the `G(O_S)`-groupoid on
`G(K_S)/G(A_S)` to the `G(O_S) × G(A_S)`-groupoid on `G(K_S)`, `x ↦` a representative `g` of
`x`, `o : x → o • x` ↦ `(o, a)` with `a = g'⁻¹ o g ∈ G(A_S)`, `g'` the representative of `o • x`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
noncomputable def uniformizationQuotient {Γ O : Type*} [Group Γ] [Group O] (ι : O →* Γ)
    (A : Subgroup Γ) :
    @ActionCategory O _ (Γ ⧸ A) (MulAction.compHom _ ι) ⥤
      @ActionCategory (O × A) _ Γ (uniformizationAction ι A.subtype) :=
  letI := MulAction.compHom (Γ ⧸ A) ι; letI := uniformizationAction ι A.subtype
  { obj x := ActionCategory.objEquiv _ Γ x.back.out
    map {x y} f := ⟨(f.1, ⟨y.back.out⁻¹ * (ι f.1 * x.back.out),
        QuotientGroup.eq.1 ((QuotientGroup.out_eq' y.back).trans
          (f.2.symm.trans (congrArg (f.1 • ·) (QuotientGroup.out_eq' x.back).symm)))⟩),
      show ι f.1 * x.back.out * (y.back.out⁻¹ * (ι f.1 * x.back.out))⁻¹ = y.back.out by
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
    map_id x := Subtype.ext (Prod.ext (ActionCategory.id_val x) (Subtype.ext
      (show x.back.out⁻¹ * (ι (𝟙 x : x ⟶ x).1 * x.back.out) = 1 by
        rw [ActionCategory.id_val, map_one, one_mul, inv_mul_cancel])))
    map_comp {x y z} f g := Subtype.ext (Prod.ext (ActionCategory.comp_val f g) (Subtype.ext
      (show z.back.out⁻¹ * (ι (f ≫ g).1 * x.back.out) =
        z.back.out⁻¹ * (ι g.1 * y.back.out) * (y.back.out⁻¹ * (ι f.1 * x.back.out)) by
          rw [ActionCategory.comp_val, map_mul]
          simp only [mul_assoc, mul_inv_cancel_left]))) }

/-- `ℓ_S E` on the `G(O_S)`-groupoid on `G(K_S)/G(A_S)`, with its lifted `G(O_S)`-action: the
quotient to `Bun_G` (`uniformizationQuotient`), then (161) (`bunGToCoboundaryQuotient`), then
the `μ∞`-torsor `τ_E` on `Π^S/H¹(X∖S, Π(1))` attached to `E`, an input. `o ∈ G(O_S)` acts
`ℓ_x → ℓ_{o • x}` by `τ_E(ψ(a)⁻¹)`, trivially through `φ` as `φ ∘ ι = 1`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
See more: beilinson-drinfeld-hitchin, (161), §4.1.9, Remark.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
noncomputable def coboundaryPullback {Γ O P H : Type*} [Group Γ] [Group O] [CommGroup P]
    [CommGroup H] (ι : O →* Γ) (A : Subgroup Γ) (φ : Γ →* P) (ψ : A →* H) (ρ : H →* P)
    (hι : ∀ o, φ (ι o) = 1) (hj : ∀ a, φ (A.subtype a) = ρ (ψ a)) {D : Type*} [Category D]
    (τ : @ActionCategory H _ P (MulAction.compHom P ρ) ⥤ D) :
    @ActionCategory O _ (Γ ⧸ A) (MulAction.compHom _ ι) ⥤ D :=
  uniformizationQuotient ι A ⋙ bunGToCoboundaryQuotient ι A.subtype φ ψ ρ hι hj ⋙ τ

/-- A torsor under `A` in `A`-sets: non-empty and simply transitive.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
def _root_.CategoryTheory.Action.IsTorsor {A : Type u} [Group A] (X : Action (Type u) A) : Prop :=
  Nonempty X.V ∧ ∀ x y : X.V, ∃! a : A, (fun f : X.V ⟶ X.V => f x) (X.ρ a) = y

/-- `G(O_S)`-equivariant `μ∞`-torsors on `Bun_{G,S}`, the type of `ℓ_S E`
(`ArcEquivariantTorsor.ofCoboundary`), at a test ring `R`: a functor from the action groupoid of
`G(O_S)` on the uniformized `Bun_{G,S}` to `μ∞(R)`-torsors.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
structure ArcEquivariantTorsor (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (S : Type u) [Nonempty S] [Finite S] (C : PuncturedCurve k S) (R : Type u) [CommRing R]
    [Algebra k R] where
  /-- `x ↦ ℓ_S E_x`, with `o : x → o • x` acting `ℓ_S E_x → ℓ_S E_{o • x}`. -/
  toFunctor : ActionCategory (SemilocalArcGroup k H S R) (UniformizedBunGLevel k H S C R) ⥤
    Action (Type u) (CommGroup.torsion Rˣ)
  isTorsor (x) : (toFunctor.obj x).IsTorsor

/-- The `μ∞`-torsor `ℓ_S E` on the uniformized `Bun_{G,S}` at a test ring `R`, with its lifted
`G(O_S)`-action: `coboundaryPullback` at `G(O_S) → G(K_S)`, `G(A_S) = G(A ⊗ R)`, for the
coboundary `φ`, `ψ`, `ρ` of (161) and the `μ∞(R)`-torsor `τ_E` on `Π^S/H¹(X∖S, Π(1))`, inputs.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-pulled-back-torsor-se-bung-s-lifted-g-action. -/
noncomputable def ArcEquivariantTorsor.ofCoboundary (k : Type u) [Field k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] (S : Type u) [Nonempty S] [Finite S] (C : PuncturedCurve k S)
    (R : Type u) [CommRing R] [Algebra k R] {P Q : Type*} [CommGroup P] [CommGroup Q]
    (φ : SemilocalLoopGroup k H S R →* P)
    (ψ : (HopfAlgebra.pointsMap k H (C.expansion k R)).range →* Q)
    (ρ : Q →* P) (hι : ∀ o, φ (SemilocalArcGroup.toLoopGroup k H S R o) = 1)
    (hj : ∀ a, φ a.1 = ρ (ψ a))
    (τ : @ActionCategory Q _ P (MulAction.compHom P ρ) ⥤ Action (Type u) (CommGroup.torsion Rˣ))
    (hτ : ∀ y, (τ.obj y).IsTorsor) : ArcEquivariantTorsor k H S C R where
  toFunctor := coboundaryPullback (SemilocalArcGroup.toLoopGroup k H S R) _ φ ψ ρ hι hj τ
  isTorsor _ := hτ _

end AlgebraicGeometry

/-- `λ_L^∧` on `Y = M2^` with the action of `Γ̂ = Aut2 O ⋉ G(K)^` over `Aut2 O ⋉ G(K)`: invertible
fibres, functorial on the action groupoid of `Γ̂`, the central `G_m` fixing `Y`, acting by scalars.
See more: beilinson-drinfeld-hitchin, §4.4.14, unnumbered.
Catalogue: rt-con-lambda-l-wedge-m2-action-aut2-o-g-used-finish-proof-horizont. -/
structure CentralGroupExtension.Linearization {R Γ : Type u} [CommRing R] [Group Γ]
    (Ê : CentralGroupExtension Rˣ Γ) (Y : Type u) [MulAction Ê.carrier Y] where
  /-- The fibres `λ_y` and the action `λ_y → λ_{g • y}`. -/
  toFunctor : ActionCategory Ê.carrier Y ⥤ ModuleCat.{u} R
  invertible (y : ActionCategory Ê.carrier Y) : Module.Invertible R (toFunctor.obj y)
  inl_smul (c : Rˣ) (y : Y) : Ê.ext.inl c • y = y
  map_inl (c : Rˣ) (y : Y) : toFunctor.map (⟨Ê.ext.inl c, inl_smul c y⟩ :
    ActionCategory.objEquiv _ Y y ⟶ ActionCategory.objEquiv _ Y y) = (c : R) • 𝟙 _

/-- `λ_L^∧` on `Y = M2^` with the action of `Γ̂ = Aut2 O ⋉ G(K)^`: a linearization whose
underlying line, restricted to the discrete groupoid on `Y`, is `q^*λ⁰_L` for the pullback
`q^*` to `M2^` (a parameter; `λ⁰_L = pfaffianPullback f Pf L`).
See more: beilinson-drinfeld-hitchin, §4.4.14, unnumbered.
Catalogue: rt-con-lambda-l-wedge-m2-action-aut2-o-g-used-finish-proof-horizont. -/
structure CentralGroupExtension.HalfFormLinearization {R Γ : Type u} [CommRing R] [Group Γ]
    (Ê : CentralGroupExtension Rˣ Γ) (Y : Type u) [MulAction Ê.carrier Y] {D : Type*}
    [Category D] (q : D ⥤ (Discrete Y ⥤ ModuleCat.{u} R)) (lam0 : D)
    extends Ê.Linearization Y where
  /-- The underlying line of `λ_L^∧` is `q^*λ⁰_L`. -/
  lineIso : Discrete.functor (ActionCategory.objEquiv Ê.carrier Y) ⋙ toFunctor ≅ q.obj lam0
