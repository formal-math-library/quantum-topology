import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Canon.NumberTheory.Automorphic.TraceFormula.Stabilization.Local
import Canon.RepresentationTheory.Smooth.Character

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})

/-- The unipotent variety `U ⊆ G(K)`: the `K`-points of `G` that are unipotent (in the image of
every representation `G → GL_n`).
See more: clay-harmonic-analysis-trace-formula, §6.2, unnumbered.
Catalogue: nt-def-unipotent-variety-unipotent-orbits-and-orbital-integrals-reg. -/
def unipotentVariety : Set (G.obj (.of K K)) :=
  {g | IsUnipotentPoint G g}

/-- The unipotent orbits `O_1, …, O_r`: the conjugacy classes of `G(K)` contained in `U`.
See more: clay-harmonic-analysis-trace-formula, §6.2, unnumbered.
Catalogue: nt-def-unipotent-variety-unipotent-orbits-and-orbital-integrals-reg. -/
def unipotentOrbits : Set (ConjClasses (G.obj (.of K K))) :=
  {O | O.carrier ⊆ unipotentVariety G}

end AlgebraicGeometry.AffineGroupScheme

namespace Representation

variable {R Γ 𝔤 : Type*} [CommRing R] [Group Γ] [AddCommGroup 𝔤] [Module R 𝔤] [Module.Free R 𝔤]
  [Module.Finite R 𝔤]

/-- `T_reg`: the regular elements of `T = T(F)`, i.e. `T ∩ G_reg`. Here `Ad` is the adjoint
representation of `Γ = G(F)` on `𝔤`, `r` is the absolute rank, and `G_reg` is the locus where
the Weyl discriminant is a unit.
See more: clay-harmonic-analysis-trace-formula, §6.2, unnumbered.
Catalogue: nt-def-unipotent-variety-unipotent-orbits-and-orbital-integrals-reg. -/
def torusRegularLocus (Ad : Representation R Γ 𝔤) (r : ℕ) (T : Subgroup Γ) : Set Γ :=
  (T : Set Γ) ∩ Ad.regularSemisimpleLocus r

end Representation

namespace AlgebraicGroup

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {Γ : Type*} [Group Γ]
  [TopologicalSpace Γ]

/-- Kottwitz's constant `c(γ₀)`: the number of classes in the kernel of
`H¹(k, I₀) → H¹(k, G) ⊕ ⊕_v H¹(k_v, I₀)`, for `i : I₀ → G`. Classes are those of continuous
cocycles `a : Γ → I₀(L)` (`I₀(L)` discrete) for `ρ : Γ → Aut_k(L)`. A place `v` is given by
`e v : L → L_v`, `ρv v : Γ_v → Aut_k(L_v)` and `ι v : Γ_v → Γ`. The value is `0` if the kernel
is infinite.
See more: clay-harmonic-analysis-trace-formula, §17, unnumbered (p. 374, ⸢The formula⸣).
See more: milne-intro-shimura-varieties, p. 150, prose.
Catalogue: nt-def-kottwitz-s-constant-c-gamma-0. -/
def kottwitzConstant (I G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (i : I ⟶ G)
    (ρ : Γ →* (L ≃ₐ[k] L)) {V : Type*} (Lv : V → Type u) [∀ v, Field (Lv v)]
    [∀ v, Algebra k (Lv v)] (Γv : V → Type*) [∀ v, Group (Γv v)]
    (ρv : ∀ v, Γv v →* (Lv v ≃ₐ[k] Lv v)) (e : ∀ v, L →ₐ[k] Lv v) (ι : ∀ v, Γv v →* Γ) : ℕ :=
  Nat.card (Quot fun a b : {a : Γ → I.obj (CommAlgCat.of k L) // @Continuous _ _ _ ⊥ a ∧
      IsCocycle I ρ a ∧ Cohomologous G ρ (fun σ => (i.app _).hom (a σ)) 1 ∧
      ∀ v, Cohomologous I (ρv v) (fun σ => (I.map (CommAlgCat.ofHom (e v))).hom (a (ι v σ))) 1} =>
    Cohomologous I ρ a.1 b.1)

end AlgebraicGroup

namespace TraceFormula

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- (29.23) The orbital part `I_orb(f) = Σ_{γ ∈ Γ} a(γ) f_G(γ)` of the geometric expansion (the
`M = G` term): `Γ = Γ(G, V, ζ)`, `a = a^G` and `Θ γ = (f ↦ f_G(γ))`. For each `f` the sum has
finitely many nonzero terms (`hfin`). With `a = a^{G,E}` on `Γ_E(G, V, ζ)`, resp. `a = b^G` on
`Δ_E(G, V, ζ)`, it is `I^E_orb`, resp. `S^G_orb`, in the form (29.26).
See more: arthur-intro-trace-formula, §29, p. 229, equation (29.23).
See more: clay-harmonic-analysis-trace-formula, §29, equation (29.23).
Catalogue: nt-con-the-component-iorb-f-and-its-endoscopic-stable-analogues. -/
def orbitalComponent {Γ : Type*} (S : Set Γ) (a : Γ → ℂ) (Θ : Γ → Module.Dual ℂ H)
    (hfin : ∀ f, (S ∩ Function.support fun γ => a γ * Θ γ f).Finite) : Module.Dual ℂ H where
  toFun f := ∑ᶠ γ ∈ S, a γ * Θ γ f
  map_add' f g := by
    simp only [map_add, mul_add]
    exact finsum_mem_add_distrib' (hfin f) (hfin g)
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
    exact (mul_finsum_mem _ c).symm

/-- `S` is a discrete support set such as `Γ_E(G, V, ζ)` (resp. `Δ_E(G, V, ζ)`) for the
coefficient `a = a^{G,E}` (resp. `b^G`). That is: `S` lies in the ambient set `A` (e.g.
`Γ_E(G_{Z_V}, ζ_V)`), contains the support of `a`, and its classes `cls γ ⊆ X` form a locally
finite family.
See more: arthur-intro-trace-formula, eqs. (29.26)(a,b) and (29.27)(a,b), §29, unnumbered, p. 231.
Catalogue: nt-con-endoscopic-stable-discrete-support-sets-e-e-e-t-and-the-resu-2. -/
def IsDiscreteSupport {Γ X : Type*} [TopologicalSpace X] (cls : Γ → Set X) (A : Set Γ)
    (a : Γ → ℂ) (S : Set Γ) : Prop :=
  S ⊆ A ∧ Function.support a ⊆ S ∧ LocallyFinite fun γ : S => cls γ

end TraceFormula
