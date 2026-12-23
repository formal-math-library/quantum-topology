import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.GroupTheory.GroupAction.Hom

universe v u

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.ActionCategory

variable {M N X Z : Type*} [Monoid M] [Monoid N] [MulAction M X] [MulAction N Z]

/-- The functor `M\\X ⥤ N\\Z` induced by `φ : M →* N` and a `φ`-equivariant `f : X →ₑ[φ] Z`.
See more: gaitsgory-outline-gl2, §6.1.1.
Catalogue: rt-def-generic-parabolic-reductions-prestack-bun-p-gen-g-structure-. -/
def mapOfMonoidHom (φ : M →* N) (f : X →ₑ[φ] Z) : ActionCategory M X ⥤ ActionCategory N Z where
  obj x := (f x.back : ActionCategory N Z)
  map {x y} g := ⟨φ g.1, by
    change φ g.1 • f x.back = f y.back
    rw [← map_smulₛₗ f]
    exact congrArg f g.2⟩
  map_id _ := Subtype.ext (map_one φ)
  map_comp _ _ := Subtype.ext (map_mul φ _ _)

end CategoryTheory.ActionCategory

namespace AlgebraicGeometry

variable {GA : Type*} [Group GA] (Y : Type*) [MulAction GA Y]

/-- The groupoid of `k`-points of `Bun^{P,gen}_G`, `P(K)\\G(A)/G(O)` (`Y = G(A)/G(O)`, `PK = P(K)`):
a `G`-bundle with a generic `P`-reduction. For `PK = G(K)` this is `Bun_G(k)`.
See more: gaitsgory-outline-gl2, §6.1.1.
Catalogue: rt-def-generic-parabolic-reductions-prestack-bun-p-gen-g-structure-. -/
abbrev BunGenericReduction (PK : Subgroup GA) :=
  ActionCategory PK Y

/-- `p^enh_P : Bun^{P,gen}_G → Bun_G`, forgetting the reduction: `P(K)\\Y ⥤ G(K)\\Y`.
See more: gaitsgory-outline-gl2, §6.1.1.
Catalogue: rt-def-generic-parabolic-reductions-prestack-bun-p-gen-g-structure-. -/
def BunGenericReduction.forget {PK GK : Subgroup GA} (h : PK ≤ GK) :
    ActionCategory PK Y ⥤ ActionCategory GK Y :=
  ActionCategory.mapOfMonoidHom (Subgroup.inclusion h) ⟨id, fun _ _ => rfl⟩

/-- `ı_P : Bun_P → Bun^{P,gen}_G`: `P(K)\\P(A)/P(O) ⥤ P(K)\\G(A)/G(O)`, along the
`P(K)`-equivariant `j : P(A)/P(O) → G(A)/G(O)`. `j` is supplied; the source's `ı_P` is the case of
the natural coset map `P(A)/(G(O) ∩ P(A)) → G(A)/G(O)`, `p ↦ p G(O)`, for `P(K) ≤ P(A) ≤ G(A)`.
See more: gaitsgory-outline-gl2, §6.1.1.
Catalogue: rt-def-generic-parabolic-reductions-prestack-bun-p-gen-g-structure-. -/
def BunGenericReduction.ofBun {PK : Subgroup GA} {YP : Type*} [MulAction PK YP] (j : YP → Y)
    (hj : ∀ (m : PK) (y : YP), j (m • y) = m • j y) : ActionCategory PK YP ⥤ ActionCategory PK Y :=
  ActionCategory.mapOfMonoidHom (MonoidHom.id PK) ⟨j, hj⟩

/-- The pairs `(y, a)`, `y ∈ Bun_G^{B-gen}` and `a = γ` in the generic trivialization.
See more: gaitsgory-outline-gl2, §7.1.1.
Catalogue: rt-con-prestack-q-g-p. -/
def TwistedProd {B : Type*} [Monoid B] (A : Type*) [Monoid A] (_q : B →* A) : Type _ :=
  Y × A

/-- `b • (y, a) = (b • y, q(b) * a)`: `b` changes the trivialization of `P_T`, hence `γ`.
See more: gaitsgory-outline-gl2, §7.1.1.
Catalogue: rt-con-prestack-q-g-p. -/
instance instMulActionTwistedProd {B : Type*} [Monoid B] [MulAction B Y] {A : Type*} [Monoid A]
    (q : B →* A) : MulAction B (TwistedProd Y A q) where
  smul b p := (b • Prod.fst p, q b * Prod.snd p)
  one_smul p := by
    change ((1 : B) • p.1, q 1 * p.2) = p
    rw [one_smul, map_one, one_mul]
    rfl
  mul_smul b b' p := by
    change ((b * b') • p.1, q (b * b') * p.2) = (b • b' • p.1, q b * (q b' * p.2))
    rw [mul_smul, map_mul, mul_assoc]

variable {TZ : Type*} [CommGroup TZ]

/-- The groupoid of `k`-points of `Q_{G,P}`, `B(K)\\(G(A)/G(O) × (T/Z^0_M)(K))`, `q : B(K) → T(K) →
(T/Z^0_M)(K)`, `γ : P_T ×^T T/Z^0_M ≅ ρ̌(ω_X) ×^{G_m} T/Z^0_M`. For `q` onto it is
`Z^0_M(K)·N(K)\\G(A)/G(O)`; `P = B` (`TZ` trivial) gives `Bun_G^{B-gen}`, `P = G` gives `Q_{G,G}`.
See more: gaitsgory-outline-gl2, §7.1.1.
Catalogue: rt-con-prestack-q-g-p. -/
abbrev ParabolicWhittakerPrestack (BK : Subgroup GA) (q : BK →* TZ) :=
  ActionCategory BK (TwistedProd Y TZ q)

/-- The forgetful map `r_{G,P} : Q_{G,P} → Bun_G`, `(y, γ) ↦ y`, for `B(K) ≤ G(K)`.
See more: gaitsgory-outline-gl2, §7.1.1.
Catalogue: rt-con-prestack-q-g-p. -/
def ParabolicWhittakerPrestack.toBunG {BK GK : Subgroup GA} (h : BK ≤ GK) (q : BK →* TZ) :
    ParabolicWhittakerPrestack Y BK q ⥤ ActionCategory GK Y :=
  ActionCategory.mapOfMonoidHom (Subgroup.inclusion h) ⟨Prod.fst, fun _ _ => rfl⟩

variable {Λ K : Type*} [AddCommMonoid Λ] [Field K]

/-- The action of `B(K)` on `γ ∈ Hom(Λ^{pos,sat}_G, K)`: `b ↦ (µ ↦ µ(t(b)))`, `ch b µ = µ(t(b))`.
See more: gaitsgory-outline-gl2, §8.2.1.
Catalogue: rt-con-prestack-q-ext-g-g. -/
def extendedWhittakerAction {BK : Subgroup GA} (ch : BK →* (Multiplicative Λ →* Kˣ)) :
    BK →* (Multiplicative Λ →* K) where
  toFun b := (Units.coeHom K).comp (ch b)
  map_one' := by
    ext
    simp only [map_one, MonoidHom.comp_one, MonoidHom.toAdditiveRight_apply_apply,
      MonoidHom.one_apply, ofMul_one, toMul_zero]
  map_mul' _ _ := by
    ext
    simp only [map_mul, MonoidHom.toAdditiveRight_apply_apply, MonoidHom.coe_comp,
      Function.comp_apply, MonoidHom.mul_apply, Units.coeHom_apply, ofMul_mul,
      toMul_add, toMul_ofMul]

/-- The groupoid of `k`-points of `Q^ext_{G,G}`, `B(K)\\(G(A)/G(O) × Hom(Λ^{pos,sat}_G, K))`: the
map `γ(µ) : µ(P_T) → (ω_X^{1/2})^{⟨µ,2ρ̌⟩}` is an element of `K`, possibly `0`.
See more: gaitsgory-outline-gl2, §8.2.1.
Catalogue: rt-con-prestack-q-ext-g-g. -/
abbrev ExtendedWhittakerPrestack (BK : Subgroup GA) (ch : BK →* (Multiplicative Λ →* Kˣ)) :=
  ActionCategory BK (TwistedProd Y (Multiplicative Λ →* K) (extendedWhittakerAction ch))

/-- The forgetful map `r^ext_{G,G} : Q^ext_{G,G} → Bun_G`, `(y, γ) ↦ y`.
See more: gaitsgory-outline-gl2, §8.2.1.
Catalogue: rt-con-prestack-q-ext-g-g. -/
def ExtendedWhittakerPrestack.toBunG {BK GK : Subgroup GA} (h : BK ≤ GK)
    (ch : BK →* (Multiplicative Λ →* Kˣ)) :
    ExtendedWhittakerPrestack Y BK ch ⥤ ActionCategory GK Y :=
  ActionCategory.mapOfMonoidHom (Subgroup.inclusion h) ⟨Prod.fst, fun _ _ => rfl⟩

end AlgebraicGeometry

namespace CategoryTheory

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [BraidedCategory S]

/-- `χ^{glob,I} : Bun_{N,ρ(ω_X)} → A^r = ∏_{i ∈ I} G_a`, with components `χ^{glob,i} = cls ∘ ab_i`.
See more: glc-v-multiplicity-one, §6.2.2-6.2.4.
Catalogue: rt-con-factorization-global-additive-character-glob-through-bun-n-t. -/
def globalWhittakerCharacterComponents {Δ : Type*} {BunN BunGa Ga : S}
    [HasProduct fun _ : Δ => Ga] (ab : Δ → (BunN ⟶ BunGa)) (cls : BunGa ⟶ Ga) :
    BunN ⟶ ∏ᶜ fun _ : Δ => Ga :=
  Pi.lift fun i => ab i ≫ cls

/-- The sum map `A^r → A^1`, `Σ_i pr_i`, in the additive monoid `Hom(A^r, G_a)`.
See more: glc-v-multiplicity-one, §6.2.2-6.2.4.
Catalogue: rt-con-factorization-global-additive-character-glob-through-bun-n-t. -/
def piSum (Δ : Type*) [Fintype Δ] (Ga : S) [AddMonObj Ga] [IsCommAddMonObj Ga]
    [HasProduct fun _ : Δ => Ga] : (∏ᶜ fun _ : Δ => Ga) ⟶ Ga :=
  ∑ i, Pi.π (fun _ : Δ => Ga) i

/-- The descent `χ^{glob,I}/T : Bun_{N,ρ(ω_X)}/T → A^r/T` of the `T`-equivariant `χ^{glob,I}` to the
quotients by the torus `T`, which acts on `A^r` through `T → T_ad ≅ G_m^r`.

The quotients are those of stacks, not of spaces of orbits: a `U`-point of `X/T` is a `U`-point of
`X`, and the isomorphisms from `x` to `y` are the `U`-points `t` of `T` with `t • x = y`.  So the
descent is given, for every `U`, by a functor between these groupoids that is `χ^{glob,I}` on the
objects and the identity on the elements of `T`.  There is one exactly when `χ^{glob,I}` is
equivariant, and the square that it forms with `χ^{glob,I}` and the two quotient maps is always
cartesian.  The groupoids here are those of the quotient prestack; the quotient stack arises from
them by gluing.
See more: glc-v-multiplicity-one, §6.2.2-6.2.4.
Catalogue: rt-con-factorization-global-additive-character-glob-through-bun-n-t. -/
structure GlobalWhittakerCharacterDescent (T : S) [GrpObj T] {BunN Ar : S} [ModObj T BunN]
    [ModObj T Ar] (χI : BunN ⟶ Ar) where
  /-- `χ^{glob,I}/T` on the `U`-points of `Bun_{N,ρ(ω_X)}/T`. -/
  descent (U : S) : ActionCategory (U ⟶ T) (U ⟶ BunN) ⥤ ActionCategory (U ⟶ T) (U ⟶ Ar)
  /-- The square of `χ^{glob,I}`, `χ^{glob,I}/T` and the two quotient maps commutes. -/
  descent_obj (U : S) (x : U ⟶ BunN) : ((descent U).obj x).back = x ≫ χI
  /-- The descent does not change the elements of `T`. -/
  descent_map (U : S) {x y : ActionCategory (U ⟶ T) (U ⟶ BunN)} (t : x ⟶ y) :
    ((descent U).map t).1 = t.1

variable [HasPullbacks S]

/-- `MOp-hat^{mer,mon-free P̌⁻,glob}_{Ǧ,P̌⁻,Z⊆}`, the fibre product (13.13): Miura data
`mu : MOp → Op^loc`, over `Z⊆` by `muZ`, and global opers `res : Op^glob_Z → Op^loc`, over `Z` by
`πG`, matching in `Op^loc` and over `Z` along `pr = pr_{small,Z} : Z⊆ → Z`.
See more: glc-iii-parabolic-induction, §13.2.5.
Catalogue: rt-con-map-e-glob-refining-glob-z. -/
abbrev miuraOperGlobalFiber {MOp OpLoc OpGlob Zsub Z : S} (mu : MOp ⟶ OpLoc) (muZ : MOp ⟶ Zsub)
    (pr : Zsub ⟶ Z) (res : OpGlob ⟶ OpLoc) (πG : OpGlob ⟶ Z) : S :=
  pullback (lift mu (muZ ≫ pr)) (lift res πG)

/-- `e^glob : MOp-hat_{Z⊆} → Op^{mon-free,glob}_{Ǧ,Z} ×_{LS_Ǧ × Z} (LS_{P̌⁻} × Z)`: the oper and the
glued `P̌⁻`-local system `glue` (inducing the oper's `Ǧ`-local system) at the point of `Z`.
See more: glc-iii-parabolic-induction, §13.2.5.
Catalogue: rt-con-map-e-glob-refining-glob-z. -/
def miuraOperGlobalMap {MOp OpLoc OpGlob Zsub Z LSG LSP : S} {mu : MOp ⟶ OpLoc}
    {muZ : MOp ⟶ Zsub} {pr : Zsub ⟶ Z} {res : OpGlob ⟶ OpLoc} {πG : OpGlob ⟶ Z}
    (oLS : OpGlob ⟶ LSG) (ind : LSP ⟶ LSG) (glue : miuraOperGlobalFiber mu muZ pr res πG ⟶ LSP)
    (hglue : (pullback.snd _ _ : miuraOperGlobalFiber mu muZ pr res πG ⟶ OpGlob) ≫ oLS =
      glue ≫ ind) :
    miuraOperGlobalFiber mu muZ pr res πG ⟶ pullback (lift oLS πG) (ind ▷ Z) :=
  pullback.lift (pullback.snd _ _) (lift glue (pullback.snd _ _ ≫ πG)) (by
    ext <;> simp only [comp_lift, hglue, lift_fst, lift_snd, lift_whiskerRight])

end CategoryTheory
