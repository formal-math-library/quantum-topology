import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Orbit
import Canon.RepresentationTheory.Endoscopy.Datum
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.PontryaginDual

universe u

open MeasureTheory Pointwise

noncomputable section

namespace MulAction

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measures `dg` on `G = G(F_v)` normalised by `vol(K) = 1` (`K = G(O_v)`) and `dt` on
`I ≤ G` (`I = I_γ(F_v)`), and the quotient measure `dg/dt` on the right cosets `I \ G`, i.e. the
measure satisfying Weil's formula `∫_G φ dg = ∫_{I\G} ∫_I φ(t g) dt d(dg/dt)` on `C_c(G)`: the
quotient Haar data `MeasureTheory.QuotientHaarData G I` (whose `dh` is `dg`) with `vol(K) = 1`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.7, prose (before
Définition 1.7.1), p. 16.
Catalogue: nt-def-orbital-integral-11. -/
structure OrbitalMeasure [IsTopologicalGroup G] [LocallyCompactSpace G] (K I : Subgroup G)
    extends QuotientHaarData G I where
  /-- The normalisation `vol(G(O_v), dg) = 1`. -/
  dg_K : dh K = 1

variable [IsTopologicalGroup G] [LocallyCompactSpace G] {X : Type*} [MulAction G X]
  {K I : Subgroup G}

/-- The orbital integral `O_γ(f, dt) = ∫_{I\G} f(ad(g)⁻¹ γ) dg/dt` of `f : 𝔤(F_v) → ℂ` along `γ`,
for `I = I_γ(F_v)` the centraliser `stabilizer G γ` (`g ↦ f(g⁻¹ • γ)` is left `I`-invariant).
The value does not depend on the representatives `q.out` exactly when `I ≤ stabilizer G γ`
(the local `I = I_γ` and the global `G_γ(F) ≤ G_γ(𝔸)`); for any other `I` it is junk, fixed by
the choice made by `Quotient.out`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.7, prose (before
Définition 1.7.1), p. 16.
Catalogue: nt-def-orbital-integral-11. -/
def OrbitalMeasure.orbitalIntegral (D : OrbitalMeasure K I) (γ : X) (f : X → ℂ) : ℂ :=
  ∫ q, f (q.out⁻¹ • γ) ∂D.quot

end MulAction

namespace RefinedNotions

open GaloisCohomology

/-- The map `inv` gives the invariants `inv(γ₀, γ) ∈ H¹(F_v, I_{γ₀})` of the elements of a stable
class. Here `𝒢 = G(F̄_v)` acts on `𝒳 = 𝔤(F̄_v)`, the Galois group `Γ` acts on `𝒢` through `ρ`, and
`e` sends the elements `γ` of the class to `𝒳`. The invariant of `γ` is the class of the cocycle
`σ ↦ g⁻¹ σ(g)`, for `g ∈ 𝒢` with `g • γ₀ = γ`. The bijection `θ` identifies `H¹(F_v, I_{γ₀})` with a
commutative group `A`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.5.1, p. 14. -/
structure IsGaloisInvariant {Γ 𝒢 𝒳 S A : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢]
    [MulAction 𝒢 𝒳] [CommGroup A] (ρ : Γ →* MulAut 𝒢) (γ₀ : 𝒳)
    (θ : H1 ρ (MulAction.stabilizer 𝒢 γ₀) ≃ A) (e : S → 𝒳) (inv : S → A) : Prop where
  /-- The product of two cocycles goes to the product in `A`. -/
  map_mul : ∀ c c' c'' : cocycles ρ (MulAction.stabilizer 𝒢 γ₀), c''.1 = c.1 * c'.1 →
    θ (Quotient.mk _ c'') = θ (Quotient.mk _ c) * θ (Quotient.mk _ c')
  /-- The value at `γ` is the class `inv(γ₀, γ)`. -/
  symm_inv_mem : ∀ γ, θ.symm (inv γ) ∈ stableInv ρ γ₀ (e γ)

end RefinedNotions

namespace Endoscopy

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {X : Type*} [MulAction G X]

/-- Orbital measures and labels for the `G(F_v)`-classes in a stable class `S = χ⁻¹(a)(F_v)`: a
basepoint `γ₀ = ε(a)`, isomorphisms `J_a ≃* I_γ` compatible with conjugation (`J_a ≅ I_γ` is
canonical), orbital measures with a common `dg` and `dt_v` on `J = J_a(F_v)` transported to `I_γ`,
and a map `inv : S → A` that is constant on `G(F_v)`-classes, injective on them and trivial at `γ₀`.

The labels of the source are the invariants `inv(γ₀, γ) ∈ H¹(F_v, I_{γ₀}) = A`. This structure
admits any labels, so it is wider than the source: the κ-orbital integrals of the source are those
of the data with `RefinedNotions.IsGaloisInvariant`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 1.7.1, p. 16.
Catalogue: nt-def-orbital-integral-9. -/
structure KappaOrbitalData (K : Subgroup G) (S : SubMulAction G X) {J : Type*} [Group J]
    [MeasurableSpace J] (dt : Measure J) (A : Type*) [CommGroup A] where
  /-- The basepoint `γ₀ = ε(a)` given by the Kostant section. -/
  basepoint : S
  /-- The canonical isomorphisms `J_a ≅ I_γ`. -/
  iso : ∀ γ : S, J ≃* MulAction.stabilizer G (γ : X)
  /-- Canonicity of `J_a ≅ I_γ`: `J_a ≅ I_{g γ}` is `J_a ≅ I_γ` followed by `ad(g)`. -/
  iso_smul : ∀ (g : G) (γ : S) (j : J), (iso (g • γ) j : G) = g * iso γ j * g⁻¹
  /-- The orbital measures `dg/dt_v` on `I_γ \ G`. -/
  meas : ∀ γ : S, MulAction.OrbitalMeasure K (MulAction.stabilizer G (γ : X))
  dg_eq : ∀ γ γ' : S, (meas γ).dh = (meas γ').dh
  dt_eq : ∀ γ : S, (meas γ).dt = dt.map (iso γ)
  /-- The label of the class of `γ`, in the source `inv(γ₀, γ) ∈ H¹(F_v, I_{γ₀})`. -/
  inv : S → A
  inv_basepoint : inv basepoint = 1
  inv_smul : ∀ (g : G) (γ : S), inv (g • γ) = inv γ
  /-- `inv(γ₀, -)` is injective on `G(F_v)`-classes. -/
  inv_injective : ∀ γ γ' : S, inv γ = inv γ' → ∃ g : G, g • γ = γ'

variable {K : Subgroup G} {S : SubMulAction G X} {J : Type*} [Group J] [MeasurableSpace J]
  {dt : Measure J} {A : Type*} [CommGroup A]

/-- The κ-orbital integral `O_a^κ(f, dt_v) = Σ_γ ⟨inv(γ₀, γ), κ⟩ O_γ(f, dt_v)`, `γ` over the
`G(F_v)`-classes in the stable class, `⟨-, κ⟩ : H¹(F_v, I_{γ₀}) → ℂˣ` the Tate–Nakayama character.
It depends on the labels `inv` of `D`, which are those of the source if `D.inv` satisfies
`RefinedNotions.IsGaloisInvariant`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, Définition 1.7.1, p. 16.
Catalogue: nt-def-orbital-integral-9. -/
def KappaOrbitalData.kappaOrbitalIntegral (D : KappaOrbitalData K S dt A) (κ : A →* ℂˣ)
    (f : X → ℂ) : ℂ :=
  ∑ᶠ c : MulAction.orbitRel.Quotient G S,
    (κ (D.inv c.out) : ℂ) * (D.meas c.out).orbitalIntegral (c.out : X) f

/-- The κ-orbital integral `O^κ_a(f, dt_v)` of a pointed endoscopic datum `(κ, ρ_κ)`: `κ ∈ T̂`
paired with `H¹(F_v, I_{γ₀})` by the Tate–Nakayama map `tn : T̂ → (A →* ℂˣ)` (only its value
at `κ` enters); `a_H ↦ a` and `J_a ≅ J_{H,a_H}` only transport `dt_v`, leaving it unchanged. The
labels are those of `D`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.11, unnumbered (setup
preceding Théorème 1.11.1), p. 22.
Catalogue: nt-def-orbital-integral-10. -/
def PointedEndoscopicDatum.kappaOrbitalIntegral {Ghat : Type u} [Group Ghat] [TopologicalSpace Ghat]
    [IsTopologicalGroup Ghat] {O : Type*} [Group O] [MulDistribMulAction O Ghat]
    [ContinuousConstSMul O Ghat] {T : Subgroup Ghat} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {ρG : Γ →* O} (E : PointedEndoscopicDatum O T ρG) (tn : T → A →* ℂˣ)
    (D : KappaOrbitalData K S dt A) (f : X → ℂ) : ℂ :=
  D.kappaOrbitalIntegral (tn ⟨E.κ, E.mem_torus⟩) f

/-- `1_D = ⊗_v 1_{D_v} : 𝔤(𝔸) → ℂ`, the indicator of `{x | ∀ v, x_v ∈ ϖ_v^{-d_v} 𝔤(O_v)}`, for
components `x ↦ x_v`, uniformisers `ϖ_v`, lattices `L_v = 𝔤(O_v)` and a divisor `D = Σ d_v v`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, unnumbered (item (4) in
the list following (1.13.1)), p. 26.
Catalogue: nt-def-global-orbital-integral-2. -/
def divisorIndicator {Y V : Type*} {F 𝔤 : V → Type*} [∀ v, Field (F v)] [∀ v, AddCommGroup (𝔤 v)]
    [∀ v, Module (F v) (𝔤 v)] (comp : ∀ v, Y → 𝔤 v) (ϖ : ∀ v, F v) (L : ∀ v, Set (𝔤 v))
    (d : V →₀ ℤ) : Y → ℂ :=
  {x | ∀ v, comp v x ∈ (ϖ v ^ (-d v)) • L v}.indicator 1

/-- The data of a global orbital integral: orbital measures on `G_γ(F) \ G(𝔸)`, `G_γ(F) ≤ G(𝔸)`
fixing `γ ∈ 𝔤(F)` and carrying counting measure, `dg` normalised by `vol(G(O_𝔸)) = 1`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, unnumbered (item (4) in
the list following (1.13.1)), p. 26.
Catalogue: nt-def-global-orbital-integral-2. -/
structure GlobalOrbitalMeasure (K I : Subgroup G) (γ : X) extends MulAction.OrbitalMeasure K I where
  le_stabilizer : I ≤ MulAction.stabilizer G γ
  dt_eq_count : dt = Measure.count

/-- The global orbital integral `O_γ(1_D) = ∫_{G_γ(F)\G(𝔸)} 1_D(ad(g)⁻¹ γ) dg`, for `D = Σ d_v v`
with all `d_v` even.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, unnumbered (item (4) in
the list following (1.13.1)), p. 26.
Catalogue: nt-def-global-orbital-integral-2. -/
def GlobalOrbitalMeasure.globalOrbitalIntegral {I : Subgroup G} {γ : X}
    (D : GlobalOrbitalMeasure K I γ) {V : Type*} {F 𝔤 : V → Type*} [∀ v, Field (F v)]
    [∀ v, AddCommGroup (𝔤 v)] [∀ v, Module (F v) (𝔤 v)] (comp : ∀ v, X → 𝔤 v) (ϖ : ∀ v, F v)
    (L : ∀ v, Set (𝔤 v)) (d : {d : V →₀ ℤ // ∀ v, Even (d v)}) : ℂ :=
  D.orbitalIntegral γ (divisorIndicator comp ϖ L d.1)

end Endoscopy

namespace Endoscopy

variable {V : Type*} {G X J A : V → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, MeasurableSpace (G v)]
  [∀ v, BorelSpace (G v)] [∀ v, MulAction (G v) (X v)] [∀ v, Group (J v)]
  [∀ v, MeasurableSpace (J v)] [∀ v, CommGroup (A v)] {K : ∀ v, Subgroup (G v)}
  {S : ∀ v, SubMulAction (G v) (X v)} {dt : ∀ v, Measure (J v)}

/-- The global κ-orbital integral `O^κ_a(f, ⊗_v dt_v) = Σ_{(γ_v)} (∏_v ⟨inv_v(γ₀, γ_v), κ⟩)
O_{γ_v}(f_v, dt_v)` (for `f_v = 1_{D_v}`), `(γ_v)` over families of `G(F_v)`-classes in the local
stable classes of `a` with `inv_v(γ₀, γ_v) = 1` for almost all `v`, `κ ∈ Ĵ_a` paired with
`H¹(F_v, J_a)` through `pair v : H¹(F_v, J_a) → (Ĵ_a)^*` (the Pontryagin dual). The labels `inv_v`
are those of `D v`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.13, equations
(1.13.7)-(1.13.8), p. 28.
Catalogue: nt-def-global-orbital-integral. -/
def globalKappaOrbitalIntegral (D : ∀ v, KappaOrbitalData (K v) (S v) (dt v) (A v))
    {Jhat : Type*} [CommGroup Jhat] [TopologicalSpace Jhat]
    (pair : ∀ v, A v →* PontryaginDual Jhat) (κ : Jhat) (f : ∀ v, X v → ℂ) : ℂ :=
  ∑ᶠ c : {c : ∀ v, MulAction.orbitRel.Quotient (G v) (S v) //
      {v | (D v).inv (c v).out ≠ 1}.Finite},
    ∏ᶠ v, Circle.coeHom (pair v ((D v).inv (c.1 v).out) κ) *
      ((D v).meas (c.1 v).out).orbitalIntegral ((c.1 v).out : X v) (f v)

end Endoscopy
