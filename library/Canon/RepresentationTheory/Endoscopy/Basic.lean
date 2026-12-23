import Canon.NumberTheory.Automorphic.LGroup
import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Canon.RepresentationTheory.Algebraic.GoodFiltration
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic.Group
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

universe u v w

open HopfAlgebra
open scoped TensorProduct Pointwise

noncomputable section

namespace ComplementaryLemmas

/-- The homomorphism `H(ℂ) → G(ℂ)` of a morphism `H → G` of complex algebraic groups, given by the
map `ℂ[G] → ℂ[H]` on functions. -/
abbrev complexPointsMap {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (φ : A →ₐc[ℂ] B) : Points ℂ B ℂ →* Points ℂ A ℂ :=
  ((pointsRestriction φ).app (.of ℂ ℂ)).hom

/-- The action on `G(ℂ)` of a group that acts on the complex algebraic group `G = Spec A`, the one
of the semidirect product `LanglandsDual.SemidirectLGroup`. -/
def complexPointsAction {Γ : Type*} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    (a : Γ →* CategoryTheory.Aut (convPointsFunctor ℂ A)) : Γ →* MulAut (Points ℂ A ℂ) where
  toFun γ := ((a γ).app (.of ℂ ℂ)).groupIsoToMulEquiv
  map_one' := by ext x; rw [map_one]; rfl
  map_mul' γ δ := by ext x; rw [map_mul]; rfl

/-- The connected component of `1` in a subset of `G(ℂ)`, for the complex topology. -/
def identityComponent {A : Type} [CommRing A] [HopfAlgebra ℂ A] (S : Set (Points ℂ A ℂ)) :
    Set (Points ℂ A ℂ) :=
  @connectedComponentIn _ (LanglandsDual.pointsTopology ℂ A) S 1

end ComplementaryLemmas

open ComplementaryLemmas

section Triple

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {ι X Y : Type*} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {P : RootDatum ι X Y} {μ : Γ →* P.Aut}

/-- An endoscopic triple `(H, s, η)` for a connected reductive group `G` over a local or global
field with Galois group `Γ` [Kot84, 7.4]. Here `G` is given by its L-group datum, and `D` is the
family of decomposition groups (the one group `Γ` for a local field). The group `H` is connected
reductive and quasi-split; it is given by the action of `Γ` on its root datum and by its L-group
datum, so that `Ĥ` is a complex reductive group. Then `s` is an element of `Z(Ĥ)`, hence semisimple,
and `η : Ĥ → Ĝ` is an embedding with (7.4.1) `η(Ĥ) = Cent(η(s), Ĝ)°`, (7.4.2) the conjugacy class of
`η` under `Ĝ` is `Γ`-stable, (7.4.3) the image of `s` in `Z(Ĥ)/Z(Ĝ)` is `Γ`-fixed and its coboundary
`σ ↦ σ(s)s⁻¹` in `H¹(F, Z(Ĝ))` is trivial on every decomposition group.
See more: caraiani-scholze-generic-part, p. 72, prose.
Catalogue: nt-def-endoscopic-triple. -/
structure EndoscopicTriple (G : RootPairing.LGroupDatum P μ) {V : Type w} (D : V → Subgroup Γ) where
  /-- The set of roots of `H`. -/
  Roots : Type
  /-- The characters of a maximal torus of `H`. -/
  Characters : Type
  /-- The cocharacters of that torus. -/
  Cocharacters : Type
  [finite_roots : Finite Roots]
  [addCommGroup_characters : AddCommGroup Characters]
  [addCommGroup_cocharacters : AddCommGroup Cocharacters]
  [finite_characters : Module.Finite ℤ Characters]
  [finite_cocharacters : Module.Finite ℤ Cocharacters]
  /-- The root datum of `H`. -/
  rootDatum : RootDatum Roots Characters Cocharacters
  /-- The action of `Γ` on the root datum of `H`. -/
  galois : Γ →* rootDatum.Aut
  /-- The L-group datum of `H`: the complex reductive group `Ĥ` with its action of `Γ`. -/
  H : RootPairing.LGroupDatum rootDatum galois
  /-- The element `s ∈ Ĥ`. -/
  s : Points ℂ H.Hopf ℂ
  /-- `s` is central in `Ĥ`. -/
  s_mem_center : s ∈ Subgroup.center (Points ℂ H.Hopf ℂ)
  /-- The morphism `η : Ĥ → Ĝ`, on functions. -/
  η : G.Hopf →ₐc[ℂ] H.Hopf
  /-- `η` is a closed embedding. -/
  surjective_η : Function.Surjective η
  /-- (7.4.1): `η(Ĥ) = Cent(η(s), Ĝ)°`. -/
  range_eq : Set.range (complexPointsMap η) =
    identityComponent (Subgroup.centralizer {complexPointsMap η s})
  /-- (7.4.2): the `Ĝ`-conjugacy class of `η` is `Γ`-stable. -/
  conj_stable : ∀ σ, ∃ g, ∀ h, complexPointsAction G.action σ (complexPointsMap η h) =
    g * complexPointsMap η (complexPointsAction H.action σ h) * g⁻¹
  /-- (7.4.3), first half: the image of `s` in `Z(Ĥ)/Z(Ĝ)` is `Γ`-fixed. -/
  s_mod_center : ∀ σ, complexPointsMap η (complexPointsAction H.action σ s * s⁻¹) ∈
    Subgroup.center (Points ℂ G.Hopf ℂ)
  /-- (7.4.3), second half: the coboundary `σ ↦ σ(s)s⁻¹` is trivial in `H¹(D v, Z(Ĝ))` for
  every decomposition group `D v`. -/
  s_locallyTrivial : ∀ v, ∃ z ∈ Subgroup.center (Points ℂ G.Hopf ℂ), ∀ σ ∈ D v,
    complexPointsMap η (complexPointsAction H.action σ s * s⁻¹) =
      complexPointsAction G.action σ z * z⁻¹

namespace EndoscopicTriple

variable {G : RootPairing.LGroupDatum P μ} {V : Type w} {D : V → Subgroup Γ}

instance (T : EndoscopicTriple G D) : Finite T.Roots := T.finite_roots
instance (T : EndoscopicTriple G D) : AddCommGroup T.Characters := T.addCommGroup_characters
instance (T : EndoscopicTriple G D) : AddCommGroup T.Cocharacters := T.addCommGroup_cocharacters
instance (T : EndoscopicTriple G D) : Module.Finite ℤ T.Characters := T.finite_characters
instance (T : EndoscopicTriple G D) : Module.Finite ℤ T.Cocharacters := T.finite_cocharacters

/-- The complex dual group `Ĥ`. -/
abbrev Hhat (T : EndoscopicTriple G D) : Type := Points ℂ T.H.Hopf ℂ

/-- The action of `Γ` on `Ĥ`. -/
abbrev ρH (T : EndoscopicTriple G D) : Γ →* MulAut T.Hhat := complexPointsAction T.H.action

/-- The embedding `η : Ĥ → Ĝ` on complex points. -/
abbrev ηHom (T : EndoscopicTriple G D) : T.Hhat →* Points ℂ G.Hopf ℂ := complexPointsMap T.η

/-- The subgroup `η(Ĥ)` of `Ĝ`. -/
abbrev image (T : EndoscopicTriple G D) : Subgroup (Points ℂ G.Hopf ℂ) := T.ηHom.range

/-- `(H, s, η)` is elliptic if `η((Z(Ĥ)^Γ)°) ⊆ Z(Ĝ)`.
See more: caraiani-scholze-generic-part, p. 72, prose.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
def IsElliptic (T : EndoscopicTriple G D) : Prop :=
  T.ηHom '' identityComponent {h | h ∈ Subgroup.center T.Hhat ∧ ∀ σ, T.ρH σ h = h} ⊆
    Subgroup.center (Points ℂ G.Hopf ℂ)

/-- `(β, g)` is an isomorphism `T → T'` in Shin's sense: `β : Ĥ ≃ Ĥ'` (dual to an `F`-isomorphism,
so `Γ`-equivariant up to inner automorphisms of `Ĥ'`) with `η' ∘ β = Int(g) ∘ η` and
`β(s) ≡ s'` modulo `Z(Ĝ)`. As `η` and `η'` are embeddings, `β` is a morphism of algebraic groups.
See more: caraiani-scholze-generic-part, p. 72, prose.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
def IsIsoVia (T T' : EndoscopicTriple G D) (β : T.Hhat ≃* T'.Hhat) (g : Points ℂ G.Hopf ℂ) : Prop :=
  (∀ σ, ∃ h', ∀ h, β (T.ρH σ h) = h' * T'.ρH σ (β h) * h'⁻¹) ∧
    (∀ h, T'.ηHom (β h) = g * T.ηHom h * g⁻¹) ∧
      T'.ηHom (β T.s) * (T'.ηHom T'.s)⁻¹ ∈ Subgroup.center (Points ℂ G.Hopf ℂ)

/-- Isomorphism of endoscopic triples (Shin's notion, [Shi10, 2.1]).
See more: caraiani-scholze-generic-part, p. 72, prose.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
def Iso (T T' : EndoscopicTriple G D) : Prop := ∃ β g, IsIsoVia T T' β g

/-- `Aut(H, s, η)` as the elements `g ∈ Ĝ` underlying a self-isomorphism of the triple.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
def autSet (T : EndoscopicTriple G D) : Set (Points ℂ G.Hopf ℂ) := {g | ∃ β, IsIsoVia T T β g}

/-- `Out(H, s, η) = Aut(H, s, η)/η(Ĥ)`, as a set of cosets of `η(Ĥ)` in `Ĝ`.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
def Out (T : EndoscopicTriple G D) : Set (Points ℂ G.Hopf ℂ ⧸ T.image) :=
  QuotientGroup.mk '' T.autSet

/-- Kottwitz's constant `ι(G, H) = τ(G) τ(H)⁻¹ |Out(H, s, η)|⁻¹`, the Tamagawa numbers `τG = τ(G)`,
`τH = τ(H)` being inputs (`Nat.card` is `0` on an infinite `Out`, giving `0`).
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-constant-g-h. -/
def kottwitzConstant (T : EndoscopicTriple G D) (τG τH : ℝ) : ℝ :=
  τG * τH⁻¹ * (Nat.card T.Out : ℝ)⁻¹

end EndoscopicTriple

/-- `E^ell(G)`: elliptic endoscopic triples for `G` modulo isomorphism.
See more: caraiani-scholze-generic-part, p. 72, prose.
Catalogue: nt-def-elliptic-endoscopic-datum-2. -/
def EllipticEndoscopicClasses (G : RootPairing.LGroupDatum P μ) {V : Type w}
    (D : V → Subgroup Γ) : Type _ :=
  Quot fun T T' : {T : EndoscopicTriple G D // T.IsElliptic} => T.1.Iso T'.1

end Triple

section GaloisCohomology

variable (Γ : Type u) [Group Γ] (A : Type v) [Group A] [TopologicalSpace Γ] (ρ : Γ →* MulAut A)

/-- Continuous `1`-cocycles `Γ → A` (discrete `A`): `c(στ) = c(σ) σ(c(τ))`.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-ker-1. -/
def galoisCocycles : Set (Γ → A) :=
  {c | IsLocallyConstant c ∧ ∀ σ τ, c (σ * τ) = c σ * ρ σ (c τ)}

/-- Cohomologous cocycles: `c' σ = a⁻¹ c(σ) σ(a)`.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-ker-1. -/
def galoisCohomologous : Setoid (galoisCocycles Γ A ρ) where
  r c c' := ∃ a : A, ∀ σ, c'.1 σ = a⁻¹ * c.1 σ * ρ σ a
  iseqv := ⟨fun _ => ⟨1, fun σ => by simp only [inv_one, one_mul, map_one, mul_one]⟩,
    fun ⟨a, h⟩ => ⟨a⁻¹, fun σ => by rw [h σ, map_inv]; group⟩,
    fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a * b, fun σ => by rw [h' σ, h σ, map_mul]; group⟩⟩

/-- The pointed set `H¹(Γ, A)`.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-ker-1. -/
def GaloisH1 : Type _ := Quotient (galoisCohomologous Γ A ρ)

/-- Localisation data: places `V`; for each `v`, `i v : Γ_v = Gal(F̄_v/F_v) → Γ`, the group
`A_v = G(F̄_v)` with its `Γ_v`-action `ρv v`, and an equivariant `j v : A → A_v`.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-ker-1. -/
structure GaloisLocalisation where
  /-- The places `v`. -/
  V : Type w
  /-- The local Galois group `Γ_v = Gal(F̄_v/F_v)`. -/
  Γv : V → Type u
  /-- The group structure of `Γ_v`. -/
  [groupΓv : ∀ v, Group (Γv v)]
  /-- The map `Γ_v → Γ` (onto a decomposition group at `v`). -/
  i : ∀ v, Γv v →* Γ
  /-- The local coefficients `A_v = G(F̄_v)`. -/
  Av : V → Type v
  /-- The group structure of `A_v`. -/
  [groupAv : ∀ v, Group (Av v)]
  /-- The action of `Γ_v` on `A_v`. -/
  ρv : ∀ v, Γv v →* MulAut (Av v)
  /-- The localisation map `A → A_v`. -/
  j : ∀ v, A →* Av v
  /-- `j v` is equivariant along `i v`. -/
  equivariant : ∀ v σ a, j v (ρ (i v σ) a) = ρv v σ (j v a)

attribute [instance] GaloisLocalisation.groupΓv GaloisLocalisation.groupAv

/-- `ker¹ = ker(H¹(Γ, A) → ∏_v H¹(Γ_v, A_v))`: the classes trivial at every place.
See more: caraiani-scholze-generic-part, Remark 5.2.4.
Catalogue: nt-def-kottwitz-s-ker-1. -/
def GaloisLocalisation.kerOne (L : GaloisLocalisation.{u, v, w} Γ A ρ) : Set (GaloisH1 Γ A ρ) :=
  {x | ∃ c : galoisCocycles Γ A ρ, Quotient.mk _ c = x ∧
    ∀ v, ∃ b : L.Av v, ∀ σ, L.j v (c.1 (L.i v σ)) = b⁻¹ * L.ρv v σ b}

end GaloisCohomology

/-- `Φ_n`, with `(Φ_n)_{ij} = (-1)^{i+1} δ_{i, n+1-j}` (1-indexed), i.e. `(-1)^i` at
`i + j = n - 1`.
See more: caraiani-scholze-generic-part, p. 73, prose.
Catalogue: nt-con-the-quasi-split-group-g-n. -/
def Matrix.alternatingAntidiagonal (n : ℕ) (α : Type*) [Ring α] : Matrix (Fin n) (Fin n) α :=
  fun i j => if (i : ℕ) + j + 1 = n then (-1) ^ (i : ℕ) else 0

/-- Entrywise `c` on matrices over `R ⊗_ℚ F`.
See more: caraiani-scholze-generic-part, p. 73, prose.
Catalogue: nt-con-the-quasi-split-group-g-n. -/
def Matrix.tensorConj {F : Type*} [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) (R : Type*)
    [CommRing R] [Algebra ℚ R] (m : ℕ) :
    Matrix (Fin m) (Fin m) (R ⊗[ℚ] F) →ₐ[ℚ] Matrix (Fin m) (Fin m) (R ⊗[ℚ] F) :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ R) c.toAlgHom).mapMatrix

/-- `G_n⃗(R) = {(λ, g) ∈ R^× × GL_n⃗(F ⊗_ℚ R) | g Φ_n⃗ ᵗg^c = λ Φ_n⃗}`, block by block, for `F` with
complex conjugation `c`.
See more: caraiani-scholze-generic-part, p. 73, prose.
Catalogue: nt-con-the-quasi-split-group-g-n. -/
def quasiSplitUnitarySimilitude (F : Type*) [Field F] [NumberField F] (c : F ≃ₐ[ℚ] F) {s : ℕ}
    (n : Fin s → ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] :
    Subgroup (Rˣ × ∀ i, (Matrix (Fin (n i)) (Fin (n i)) (R ⊗[ℚ] F))ˣ) where
  carrier := {x | ∀ i, (x.2 i : Matrix _ _ _) * Matrix.alternatingAntidiagonal (n i) _ *
    Matrix.tensorConj c R (n i) (x.2 i : Matrix _ _ _).transpose =
      algebraMap R (R ⊗[ℚ] F) x.1 • Matrix.alternatingAntidiagonal (n i) _}
  one_mem' _ := by
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, Units.val_one, Matrix.one_mul,
      Matrix.transpose_one, map_one, Matrix.mul_one, one_smul]
  mul_mem' {x y} hx hy i := by
    have step : ∀ {m} (A B Φ fA fB : Matrix (Fin m) (Fin m) (R ⊗[ℚ] F)) (a b : R ⊗[ℚ] F),
        A * Φ * fA = a • Φ → B * Φ * fB = b • Φ → A * B * Φ * (fB * fA) = (a * b) • Φ := by
      intro m A B Φ fA fB a b h1 h2
      rw [show A * B * Φ * (fB * fA) = A * (B * Φ * fB) * fA by simp only [Matrix.mul_assoc], h2,
        Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul, mul_comm]
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul, Matrix.transpose_mul,
      map_mul]
    exact step _ _ _ _ _ _ _ (hx i) (hy i)
  inv_mem' {x} hx i := by
    have step : ∀ {m} (A A' Φ fA fA' : Matrix (Fin m) (Fin m) (R ⊗[ℚ] F)) (a a' : R ⊗[ℚ] F),
        A' * A = 1 → fA * fA' = 1 → a' * a = 1 → A * Φ * fA = a • Φ → A' * Φ * fA' = a' • Φ := by
      intro m A A' Φ fA fA' a a' h1 h2 h3 h
      calc A' * Φ * fA' = a' • (A' * (a • Φ) * fA') := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, h3, one_smul]
        _ = a' • Φ := by
            rw [← h, show A' * (A * Φ * fA) * fA' = A' * A * Φ * (fA * fA') by
              simp only [Matrix.mul_assoc], h1, h2, Matrix.one_mul, Matrix.mul_one]
    simp only [Prod.fst_inv, Prod.snd_inv, Pi.inv_apply]
    exact step _ _ _ _ _ _ _ (Units.inv_mul _)
      (by rw [← map_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, map_one])
      (by rw [← map_mul, Units.inv_mul, map_one]) (hx i)

/-- An L-morphism `ᴸH = Ĥ ⋊ W → ᴸG = Ĝ ⋊ W` extending `η : Ĥ → Ĝ` (such as `η̃_{n1,n2}`, built from
a Hecke character `ψ` in [Shi11, 3.2]): a homomorphism over `W` restricting to `η` on `Ĥ`,
continuous for the product topologies, `W` being the Weil group with its topology. That `η` is a
morphism of complex groups is a condition on `η` alone and is not repeated here.
See more: caraiani-scholze-generic-part, p. 74, prose.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
structure LMorphism {W : Type u} [Group W] [TopologicalSpace W] {Hhat Ghat : Type v} [Group Hhat]
    [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat] (ρH : W →* MulAut Hhat)
    (ρG : W →* MulAut Ghat) (η : Hhat →* Ghat) where
  /-- The underlying homomorphism of L-groups. -/
  toHom : Hhat ⋊[ρH] W →* Ghat ⋊[ρG] W
  /-- `toHom` lies over `W`. -/
  right_toHom : ∀ x, (toHom x).right = x.right
  /-- `toHom` restricts to `η` on `Ĥ`. -/
  toHom_inl : ∀ h, toHom (SemidirectProduct.inl h) = SemidirectProduct.inl (η h)
  /-- `toHom` is continuous for the product topologies of `Ĥ × W` and `Ĝ × W`. -/
  continuous_toHom : Continuous fun x : Hhat × W =>
    ((toHom ⟨x.1, x.2⟩).left, (toHom ⟨x.1, x.2⟩).right)

/-- `φ^H = φ^{H,p} · φ_p^H · φ_∞^H` on `H(𝔸) = H(𝔸_f^p) × H(ℚ_p) × H(ℝ)`; the three transfers
(Langlands–Shelstad, [Shi10, §6], [Kot90, §7]) are inputs.
See more: caraiani-scholze-generic-part, Definition 5.2.2.
Catalogue: nt-def-the-endoscopic-test-function-h. -/
def endoscopicTestFunction {HAway Hp HInf Ω : Type*} [CommRing Ω] (φAway : HAway → Ω)
    (φp : Hp → Ω) (φInf : HInf → Ω) : HAway × Hp × HInf → Ω :=
  fun x => φAway x.1 * φp x.2.1 * φInf x.2.2

end
