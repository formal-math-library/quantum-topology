import Canon.AlgebraicGeometry.Group.Reductive.RegularCentralizer
import Canon.CategoryTheory.Groupoid.Basic
import Canon.NumberTheory.ArithmeticDuality.Torus
import Canon.RepresentationTheory.Homological.GroupCohomology.Continuous
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic.Group

universe u

open CategoryTheory MeasureTheory

noncomputable section

namespace AlgebraicGroup

variable {F : Type u} [Field F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) {c : CommAlgCat.{u} F ⥤ Type u}

/-- The stable (semisimple regular) conjugacy class `a ∈ c^rs(F)` of `𝔤` over `F`, as its set of
`F`-points `χ⁻¹(a)(F)`. The Chevalley map `χ : 𝔤 ⟶ c` is an input (its `Ad`-invariance, and
`a ∈ c^rs(F)`, are hypotheses of the statements).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5, prose (before 1.5.1), p. 14.
Catalogue: nt-def-stable-conjugacy-class. -/
def stableClass (χ : lieAlgebraFunctor G ⋙ forget GrpCat ⟶ c) (a : c.obj (CommAlgCat.of F F)) :
    Set (lieAlgebraPoints G (CommAlgCat.of F F)) :=
  {γ | χ.app _ γ = a}

variable {C : Type u} [CommRing C] (A : Type u) [CommRing A] [Algebra C A] {W : Type*} [Group W]
  (T : CommAlgCat.{u} C ⥤ GrpCat.{u}) (ρ : W →* (A ≃ₐ[C] A)) (act : W →* Aut T)

/-- The torus `J_a = π_a ∧^W T` over `S = Spec R`, `a : Spec R → c = Spec C` the structure map:
`R'`-points the `W`-equivariant `f : Spec(A ⊗_C R') → T` (`J¹` of `t = Spec A → c` pulled back).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, equation (1.4.2), p. 13.
Catalogue: nt-con-the-torus-j-a-attached-to-a-regular-semisimple-characteristi. -/
def torusJ (R : Type u) [CommRing R] [Algebra C R] : CommAlgCat.{u} R ⥤ GrpCat.{u} :=
  CommAlgCat.restrictScalarsAlgebraMap C R ⋙ jOne A T ρ act

/-- The pointed description `J_a = S_• ∧^{π_1, π_a^•} T` over `S = Spec F`: the twist of `T` along
`π_a^• : Gal(E/F) →* W ⋊ Out(G)`, acting on `T` through `actT`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.4.4, equation (1.4.5), p. 13.
Catalogue: nt-con-pointed-galois-theoretic-description-of-the-torus-j-a. -/
def pointedTorusJ (E : Type u) [Field E] [Algebra F E] {O : Type*} [Group O] {φ : O →* MulAut W}
    (T : CommAlgCat.{u} F ⥤ GrpCat.{u}) (πa : (E ≃ₐ[F] E) →* W ⋊[φ] O)
    (actT : W ⋊[φ] O →* Aut T) : CommAlgCat.{u} F ⥤ GrpCat.{u} :=
  galoisTwistForm E πa actT

/-- The Tamagawa number `τ(J) = vol(J(F)\J(𝔸), μ)`, `μ = ⊗_v dt_v` (`J(F)` acts by left mult.).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, preceding (1.13.4), p. 27.
Catalogue: nt-def-tamagawa-number-2. -/
def tamagawaNumber (J : CommAlgCat.{u} F ⥤ GrpCat.{u}) (𝔸 : Type u) [CommRing 𝔸] [Algebra F 𝔸]
    [MeasurableSpace (J.obj (CommAlgCat.of F 𝔸))] (μ : Measure (J.obj (CommAlgCat.of F 𝔸))) :
    ENNReal :=
  covolume (J.map (CommAlgCat.ofHom (Algebra.ofId F 𝔸))).hom.range (J.obj (CommAlgCat.of F 𝔸)) μ

end AlgebraicGroup

namespace GaloisCohomology

variable {Γ 𝒢 : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)

/-- Locally constant `1`-cocycles `c : Γ → 𝒢` valued in `S`: `c(στ) = c(σ) σ(c(τ))`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
def cocycles (S : Subgroup 𝒢) : Set (Γ → 𝒢) :=
  {c | IsLocallyConstant c ∧ (∀ σ, c σ ∈ S) ∧ ∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)}

/-- Cohomologous cocycles: `c' σ = a⁻¹ c(σ) σ(a)` for some `a ∈ S`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
def cohomologous (S : Subgroup 𝒢) : Setoid (cocycles ρ S) where
  r c c' := ∃ a ∈ S, ∀ σ, c'.1 σ = a⁻¹ * c.1 σ * ρ σ a
  iseqv := ⟨fun _ => ⟨1, S.one_mem, fun σ => by simp only [inv_one, one_mul, map_one, mul_one]⟩,
    fun ⟨a, ha, h⟩ => ⟨a⁻¹, S.inv_mem ha, fun σ => by rw [h σ, map_inv]; group⟩,
    fun ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a * b, S.mul_mem ha hb, fun σ => by
      rw [h' σ, h σ, map_mul]; group⟩⟩

/-- The pointed set `H¹(Γ, S)`; `H¹(F, I)` for `S = I(F^s)`, `H¹(F, G)` for `S = ⊤`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
def H1 (S : Subgroup 𝒢) : Type _ := Quotient (cohomologous ρ S)

/-- The map `H¹(Γ, S) → H¹(Γ, S')` induced by `S ≤ S'` (e.g. `H¹(F, I_{γ₀}) → H¹(F, G)`).
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
def H1.map {S S' : Subgroup 𝒢} (h : S ≤ S') : H1 ρ S → H1 ρ S' :=
  Quotient.map (fun c => ⟨c.1, c.2.1, fun σ => h (c.2.2.1 σ), c.2.2.2⟩)
    fun _ _ ⟨a, ha, e⟩ => ⟨a, h ha, e⟩

variable {X : Type*} [MulAction 𝒢 X] (ρX : Γ →* Equiv.Perm X)

/-- `inv(γ₀, γ) ⊆ H¹(F, I_{γ₀})`: the classes of `σ ↦ g⁻¹ σ(g)` for `g ∈ G(F^s)`, `g • γ₀ = γ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14.
Catalogue: nt-con-invariant-attached-to-a-pair-of-stably-conjugate-elements. -/
def stableInv (γ₀ γ : X) : Set (H1 ρ (MulAction.stabilizer 𝒢 γ₀)) :=
  {x | ∃ c, Quotient.mk (cohomologous ρ _) c = x ∧ ∃ g : 𝒢, g • γ₀ = γ ∧ ∀ σ, c.1 σ = g⁻¹ * ρ σ g}

/-- A pair `(c, φ)`: a cocycle `c` (a `G`-torsor `E`) and a point `φ ∈ 𝔤(F^s)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
@[ext] structure TwistedPair (ρ : Γ →* MulAut 𝒢) (X : Type*) where
  /-- The cocycle of the torsor `E`. -/
  c : Γ → 𝒢
  /-- The point of `ad(E)`, through the trivialisation over `F^s`. -/
  φ : X

/-- `h • (c, φ) = (σ ↦ h c(σ) σ(h)⁻¹, h • φ)`, the change of trivialisation by `h ∈ G(F^s)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
instance : MulAction 𝒢 (TwistedPair ρ X) where
  smul h p := ⟨fun σ => h * p.c σ * (ρ σ h)⁻¹, h • p.φ⟩
  one_smul p := TwistedPair.ext (funext fun σ => show 1 * p.c σ * (ρ σ 1)⁻¹ = _ by
    simp only [one_mul, map_one, inv_one, mul_one])
    (one_smul 𝒢 p.φ)
  mul_smul h k p := TwistedPair.ext (funext fun σ =>
    show h * k * p.c σ * (ρ σ (h * k))⁻¹ = h * (k * p.c σ * (ρ σ k)⁻¹) * (ρ σ h)⁻¹ by
      rw [map_mul]; group) (mul_smul h k p.φ)

/-- The objects of `[𝔤/G](F)`: `(c, φ)` with `c` a cocycle and `c(σ) • σ(φ) = φ` for all `σ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
def LieQuotientObj : Type _ :=
  {p : TwistedPair ρ X // p.c ∈ cocycles ρ ⊤ ∧ ∀ σ, p.c σ • ρX σ p.φ = p.φ}

/-- The groupoid `[𝔤/G](F)`, full in the action groupoid of `G(F^s)` on pairs.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
abbrev LieQuotient : Type _ :=
  InducedCategory (ActionCategory 𝒢 (TwistedPair ρ X))
    fun p : LieQuotientObj ρ ρX => ActionCategory.objEquiv 𝒢 _ p.1

/-- The functor `[χ] : [𝔤/G](F) → c`, `(c, φ) ↦ χ(φ)`, for a `G`-invariant `χ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
def chevalleyFunctor {C : Type*} (χ : X → C) (hχ : ∀ (g : 𝒢) x, χ (g • x) = χ x) :
    LieQuotient ρ ρX ⥤ Discrete C where
  obj p := ⟨χ p.1.φ⟩
  map {p q} f := eqToHom (by
    obtain ⟨g, hg⟩ := f.hom; have hg' : g • p.1 = q.1 := hg
    rw [← hg']; exact congrArg Discrete.mk (hχ g p.1.φ).symm)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The base point `(E₀, γ₀)`: the trivial torsor and `γ₀ = ε(a)`, a `Γ`-fixed point.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
def basepoint (γ₀ : X) (hγ₀ : ∀ σ, ρX σ γ₀ = γ₀) : LieQuotientObj ρ ρX :=
  ⟨⟨1, γ₀⟩, ⟨by exact IsLocallyConstant.const 1, fun _ => trivial, fun σ τ => by
    simp only [Pi.one_apply, map_one, mul_one]⟩,
    fun σ => by simp only [Pi.one_apply, one_smul, hγ₀]⟩

/-- `inv((E₀, γ₀), (E, φ)) ⊆ H¹(F, I_{γ₀})`: classes of `σ ↦ h⁻¹ c(σ) σ(h)`, `h • γ₀ = φ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.2, p. 14.
Catalogue: nt-con-the-groupoid-g-g-f-the-induced-functor-and-its-basepoint-rel. -/
def lieQuotientInv (γ₀ : X) (p : LieQuotientObj ρ ρX) : Set (H1 ρ (MulAction.stabilizer 𝒢 γ₀)) :=
  {x | ∃ c, Quotient.mk (cohomologous ρ _) c = x ∧
    ∃ h : 𝒢, h • γ₀ = p.1.φ ∧ ∀ σ, c.1 σ = h⁻¹ * p.1.c σ * ρ σ h}

variable {V : Type*} {Γv 𝒢v : V → Type*} [∀ v, Group (Γv v)] [∀ v, Group (𝒢v v)]
  (ρv : ∀ v, Γv v →* MulAut (𝒢v v)) (i : ∀ v, Γv v →* Γ) (j : ∀ v, 𝒢 →* 𝒢v v)

/-- `ker¹(F, G)`: classes in `H¹(F, G)` trivial in `H¹(F_v, G)` for every place `v`, localisation
along `i v : Gal(F̄_v/F_v) → Γ` and `j v : G(F^s) → G(F̄_v)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, item (1) after (1.13.1), p. 26.
See more: Kottwitz, *Points on some Shimura varieties over finite fields* (JAMS 1992), §7, p. 393.
Catalogue: nt-def-tate-shafarevich-set. -/
def kerOne : Set (H1 ρ ⊤) :=
  {x | ∃ c, Quotient.mk (cohomologous ρ ⊤) c = x ∧
    ∀ v, ∃ b : 𝒢v v, ∀ σ, j v (c.1 (i v σ)) = b⁻¹ * ρv v σ b}

/-- Kottwitz's `inv(γ₀, γ) ⊆ H¹(F, J_a)` for `γ ∈ 𝔤_ξ(F)`, `χ(γ) = a = χ(γ₀)`, `ξ ∈ ker¹(F, G)`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, preceding (1.13.3), p. 27.
Catalogue: nt-def-kottwitz-invariant-2. -/
def kottwitzInvariant {C : Type*} (χ : X → C) (γ₀ : X)
    (p : {p : LieQuotientObj ρ ρX // χ p.1.φ = χ γ₀ ∧
      Quotient.mk (cohomologous ρ ⊤) ⟨p.1.c, p.2.1⟩ ∈ kerOne ρ ρv i j}) :
    Set (H1 ρ (MulAction.stabilizer 𝒢 γ₀)) :=
  lieQuotientInv ρ ρX γ₀ p.1

end GaloisCohomology
