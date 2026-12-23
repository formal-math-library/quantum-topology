import Canon.RepresentationTheory.GeometricLanglands.Satake
import Canon.RepresentationTheory.GeometricLanglands.Global
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.LaurentSeries

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

/-- The two normalisations of an L-function: analytic (centre `1/2`) and arithmetic (motivic).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7 (p. 38).
Catalogue: rt-def-analytic-vs-arithmetic-conventions. -/
inductive LSeries.Normalization
  | analytic
  | arithmetic

namespace LSeries.Normalization

/-- The centre of symmetry of a weight-`w` L-function: `1/2` analytically, `(w + 1)/2`
arithmetically (then `s = 1` is the centre of `H¹` of an elliptic curve).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7 (p. 38).
Catalogue: rt-def-analytic-vs-arithmetic-conventions. -/
def center (w : ℤ) : Normalization → ℝ
  | analytic => 1 / 2
  | arithmetic => (w + 1) / 2

/-- Passing from normalisation `n` to `n'`, `L ↦ (s ↦ L(s + c_n - c_{n'}))`. It moves the centre
from `c_n` to `c_{n'}`; arithmetic to analytic is `L^an(s) = L(s + w/2)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7 (p. 38).
Catalogue: rt-def-analytic-vs-arithmetic-conventions. -/
def reindex (w : ℤ) (n n' : Normalization) : (ℂ → ℂ) ≃ (ℂ → ℂ) where
  toFun L s := L (s + ((center w n - center w n' : ℝ) : ℂ))
  invFun L s := L (s - ((center w n - center w n' : ℝ) : ℂ))
  left_inv L := funext fun s => by simp only [sub_add_cancel]
  right_inv L := funext fun s => by simp only [add_sub_cancel_right]

/-- `reindex` on values.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.7 (p. 38).
Catalogue: rt-def-analytic-vs-arithmetic-conventions. -/
@[simp]
lemma reindex_apply (w : ℤ) (n n' : Normalization) (L : ℂ → ℂ) (s : ℂ) :
    reindex w n n' L s = L (s + ((center w n - center w n' : ℝ) : ℂ)) := rfl

end LSeries.Normalization

namespace Representation

/-- Global Frobenius data on a group `Γ` (the role of `Γ_F`, `F` a global function field): places
`v`, inertia groups `I_v`, geometric Frobenius elements `Fr_v` normalising `I_v`, norms `q_v > 1`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.9, unnumbered (p. 41).
Catalogue: rt-def-l-function-langlands-parameter. -/
structure FrobeniusData (Γ : Type*) [Group Γ] where
  /-- The places of `F`. -/
  Place : Type
  /-- The inertia group `I_v`. -/
  inertia : Place → Subgroup Γ
  /-- A geometric Frobenius element `Fr_v`. -/
  frob : Place → Γ
  /-- `Fr_v` normalises `I_v`. -/
  frob_mem_normalizer : ∀ v, frob v ∈ Subgroup.normalizer (inertia v : Set Γ)
  /-- The norm `q_v` of `v`. -/
  card : Place → ℕ
  /-- `q_v > 1`. -/
  one_lt_card : ∀ v, 1 < card v

variable {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]

/-- `g ∈ N(I)` acting on the inertia invariants `V^I`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.9, unnumbered (p. 41).
Catalogue: rt-def-l-function-langlands-parameter. -/
def frobOnInvariants (ρ : Representation k Γ V) (I : Subgroup Γ) (g : Γ)
    (hg : g ∈ Subgroup.normalizer (I : Set Γ)) :
    invariants (ρ.comp I.subtype) →ₗ[k] invariants (ρ.comp I.subtype) :=
  (ρ g).restrict fun v hv => by
    rw [mem_invariants] at hv ⊢
    intro i
    have hi : g⁻¹ * i * g ∈ I := (Subgroup.mem_normalizer_iff''.mp hg i).mp i.2
    have h := hv ⟨_, hi⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h ⊢
    conv_rhs => rw [← h]
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group

/-- The local factor `det(1 - q_v^{-s} Fr_v | V^{I_v})⁻¹` of `φ` at `v`, for `V` finite-dimensional
(`φ` lands in `GL_n`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.9, unnumbered (p. 41).
Catalogue: rt-def-l-function-langlands-parameter. -/
def localLFactor [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (D : FrobeniusData Γ) (v : D.Place) (s : ℂ) : ℂ :=
  (LinearMap.det (1 - ((D.card v : ℂ) ^ (-s)) •
    ρ.frobOnInvariants (D.inertia v) (D.frob v) (D.frob_mem_normalizer v)))⁻¹

/-- The Euler product `∏_v det(1 - q_v^{-s} Fr_v | V^{I_v})⁻¹` over all places, Mathlib's
unconditional `∏'` (value `1` where it is not multipliable). It is `L(s, φ)` only where it
converges; `lFunction` is its continuation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.9, unnumbered (p. 41).
Catalogue: rt-def-l-function-langlands-parameter. -/
def eulerProduct [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (D : FrobeniusData Γ) (s : ℂ) : ℂ :=
  ∏' v, ρ.localLFactor D v s

open Classical in
/-- `L(s, φ)`, the analytic continuation of the Euler product: the function `f : ℂ → ℂ` in
meromorphic normal form on `ℂ` (`MeromorphicNFOn f univ`: removable singularities filled in, value
`0` at poles) such that on some right half-plane `σ < re s` the Euler product is multipliable with
value `f s`. By the identity theorem there is at most one such `f`. Junk value `0` (for every `s`)
when there is none.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.9, unnumbered (p. 41).
Catalogue: rt-def-l-function-langlands-parameter. -/
def lFunction [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (D : FrobeniusData Γ) (s : ℂ) : ℂ :=
  if h : ∃ f : ℂ → ℂ, MeromorphicNFOn f Set.univ ∧ ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      Multipliable (fun v => ρ.localLFactor D v z) ∧ f z = ρ.eulerProduct D z then
    h.choose s
  else 0

end Representation

namespace CategoryTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [HasShift 𝒟 ℤ] {k LG : Type u} [Field k] [Group LG]

/-- The arithmetic Plancherel algebra, multiplicity spaces `V ↦ (n ↦ Hom(δ_X ⋆ T_V, δ_X[n]))`,
for `⋆` the action of `Rep(Ǧ)` on `Shv(X_F/G_O)` and `δ_X` the basic object. There is no shear.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 8.3.4 (p. 181).
Catalogue: rt-def-unnormalized-plancherel-algebra. -/
def unnormalizedPlancherel (act : 𝒟 × FDRep k LG ⥤ 𝒟) (δ : 𝒟) :
    (FDRep k LG)ᵒᵖ ⥤ GradedObject ℤ (Type v₁) :=
  Functor.pi' fun n => (Prod.sectR δ (FDRep k LG) ⋙ act).op ⋙ yoneda.obj ((shiftFunctor 𝒟 n).obj δ)

/-- The product `PL^{(V)}_n × PL^{(W)}_m → PL^{(V ⊗ W)}_{n+m}` of the arithmetic Plancherel
algebra: `f · g` is `δ ⋆ (V ⊗ W) ≅ (δ ⋆ V) ⋆ W ⟶ δ[n] ⋆ W ≅ (δ ⋆ W)[n] ⟶ δ[m][n] ≅ δ[n + m]`,
`f ⋆ W` followed by `g[n]`. The associativity constraint `α` and the commutation `σ` of the
action with the shift are bare families; their laws are not used.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 8.3.4 (p. 181).
Catalogue: rt-def-unnormalized-plancherel-algebra. -/
def unnormalizedPlancherelMul (act : 𝒟 × FDRep k LG ⥤ 𝒟) (δ : 𝒟)
    (α : ∀ V W : FDRep k LG, act.obj (δ, V ⊗ W) ≅ act.obj (act.obj (δ, V), W))
    (σ : ∀ (n : ℤ) (W : FDRep k LG),
      act.obj ((shiftFunctor 𝒟 n).obj δ, W) ≅ (shiftFunctor 𝒟 n).obj (act.obj (δ, W)))
    {V W : FDRep k LG} {n m : ℤ} (f : (unnormalizedPlancherel act δ).obj (op V) n)
    (g : (unnormalizedPlancherel act δ).obj (op W) m) :
    (unnormalizedPlancherel act δ).obj (op (V ⊗ W)) (n + m) :=
  show act.obj (δ, V ⊗ W) ⟶ (shiftFunctor 𝒟 (n + m)).obj δ from
    (α V W).hom ≫ act.map ((show act.obj (δ, V) ⟶ (shiftFunctor 𝒟 n).obj δ from f), 𝟙 W) ≫
      (σ n W).hom ≫ (shiftFunctor 𝒟 n).map (show act.obj (δ, W) ⟶ (shiftFunctor 𝒟 m).obj δ from g) ≫
      (shiftFunctorAdd' 𝒟 m n (n + m) (add_comm m n)).inv.app δ

/-- The unit `1 ∈ PL^{(𝟙)}_0`: `δ ⋆ 𝟙 ≅ δ ≅ δ[0]`, for a bare unit constraint `ε` of the action.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 8.3.4 (p. 181).
Catalogue: rt-def-unnormalized-plancherel-algebra. -/
def unnormalizedPlancherelUnit (act : 𝒟 × FDRep k LG ⥤ 𝒟) (δ : 𝒟)
    (ε : act.obj (δ, 𝟙_ (FDRep k LG)) ≅ δ) :
    (unnormalizedPlancherel act δ).obj (op (𝟙_ (FDRep k LG))) 0 :=
  show act.obj (δ, 𝟙_ (FDRep k LG)) ⟶ (shiftFunctor 𝒟 (0 : ℤ)).obj δ from
    ε.hom ≫ (shiftFunctorZero 𝒟 ℤ).inv.app δ

variable {R A E : Type*} [Category R] [MonoidalCategory R] [Category A] [MonoidalCategory A]
  [Category E] [MonoidalCategory E]

/-- `PL_X^{(V)} = H^*_{H_O}(Gr_H, 𝔻(T_V|_{Gr_H}))` for `X = G/H`, with `res : T_V ↦ T_V|_{Gr_H}`,
Verdier duality `𝔻` on `Gr_H`, and `H = H^*_{H_O}(Gr_H, -)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Example 8.4.4 (general construction) (p. 185).
Catalogue: rt-con-product-plancherel-algebra-homogeneous-spherical-variety. -/
def homogeneousPlancherel (res : R ⥤ A) (𝔻 : Aᵒᵖ ⥤ A) (H : A ⥤ E) (V : R) : E :=
  H.obj (𝔻.obj (op (res.obj V)))

/-- The product `PL_X^{(V)} ⊗ PL_X^{(W)} ⟶ PL_X^{(V ⊗ W)}`: the cohomology product `μ`, then
`𝔻a ⋆ 𝔻b ⟶ 𝔻(a ⋆ b)` and the dual of (8.17), `r : (T_V ⋆_G T_W)|_{Gr_H} ⟶ T_V| ⋆_H T_W|`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Example 8.4.4 (general construction) (p. 185).
Catalogue: rt-con-product-plancherel-algebra-homogeneous-spherical-variety. -/
def homogeneousPlancherelMul (res : R ⥤ A) (𝔻 : Aᵒᵖ ⥤ A) (H : A ⥤ E)
    (r : ∀ V W, res.obj (V ⊗ W) ⟶ res.obj V ⊗ res.obj W)
    (κ : ∀ a b, 𝔻.obj (op a) ⊗ 𝔻.obj (op b) ⟶ 𝔻.obj (op (a ⊗ b)))
    (μ : ∀ a b, H.obj a ⊗ H.obj b ⟶ H.obj (a ⊗ b)) (V W : R) :
    homogeneousPlancherel res 𝔻 H V ⊗ homogeneousPlancherel res 𝔻 H W ⟶
      homogeneousPlancherel res 𝔻 H (V ⊗ W) :=
  μ _ _ ≫ H.map (κ _ _ ≫ 𝔻.map (r V W).op)

end CategoryTheory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- `Ť_λ(M) = a_!((δ_0^♮)^{-1} ⊠ M)` for the action `a : Loc_{G_m} × Loc_Ǧ ⟶ Loc_Ǧ` induced by a
central cocharacter `λ` and `K = (δ_0^♮)^{-1} ∈ D(Loc_{G_m})`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.5.3, unnumbered, eq. (11.24)-(11.25) (p. 236).
Catalogue: rt-con-spectral-translation-operator. -/
def spectralTranslation {L Y : C} (a : L ⊗ Y ⟶ Y) (K : F.D L) : F.D Y ⥤ F.D Y :=
  F.pull (snd L Y) ⋙ tensorLeft ((F.pull (fst L Y)).obj K) ⋙ F.pushShriek a

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry

open PowerSeries LaurentSeries

variable (k : Type u) [CommRing k]

/-- The punctured disc inside the disc, `j : D× = Spec k⸨t⸩ ⟶ D = Spec k⟦t⟧`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 13.0.2, p. 280.
Catalogue: rt-con-ufo-curve-global-geometric-conjecture. -/
def ravioloGlue : Spec (.of k⸨X⸩) ⟶ Spec (.of k⟦X⟧) :=
  Spec.map (CommRingCat.ofHom (algebraMap k⟦X⟧ k⸨X⸩))

/-- `j` is an open immersion: `k⸨t⸩ = k⟦t⟧[t⁻¹]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 13.0.2, p. 280.
Catalogue: rt-con-ufo-curve-global-geometric-conjecture. -/
instance : IsOpenImmersion (ravioloGlue k) :=
  IsOpenImmersion.of_isLocalization (PowerSeries.X : k⟦X⟧)

/-- The UFO (raviolo) `R = D ⊔_{D×} D`, two discs glued away from their origins.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 13.0.2, p. 280.
Catalogue: rt-con-ufo-curve-global-geometric-conjecture. -/
def raviolo : Scheme.{u} :=
  Limits.pushout (ravioloGlue k) (ravioloGlue k)

end AlgebraicGeometry
