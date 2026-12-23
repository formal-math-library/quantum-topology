import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Canon.RepresentationTheory.Modular.Lattice
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

namespace RootPairing

attribute [local instance] LieRing.ofAssociativeRing

variable {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- The Chevalley `ℤ`-form `𝔤_ℤ` of the semisimple Lie algebra of a reduced root datum with base `b`,
spanned by the simple coroots and one vector for every root. It consists of integral matrices in
Geck's representation, and it is the smallest Lie ring of such matrices that contains Geck's
matrices `h_i, e_i, f_i` and with `x` the divided powers `(ad e_i)^n x / n!` and `(ad f_i)^n x / n!`.
The matrices alone generate a smaller Lie ring if the root datum is not simply laced: as
`⁅e_α, e_β⁆ = ±(p + 1) e_{α+β}` with `p > 0` occurs, in `B₂` it misses `e_{2α+β}`. For a root datum
that is not reduced this is a default.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root …*, p. 7.
Catalogue: rt-def-chevalley-z-form-semisimple-lie-algebra. -/
def chevalleyZForm : LieSubalgebra ℤ (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ) :=
  sInf {L | GeckConstruction.lieAlgebra b ≤ L ∧ ∀ (i : b.support) (n : ℕ), ∀ x ∈ L, ∀ y,
    n.factorial • y = (LieAlgebra.ad ℤ _ (GeckConstruction.e i) ^ n) x ∨
      n.factorial • y = (LieAlgebra.ad ℤ _ (GeckConstruction.f i) ^ n) x → y ∈ L}

/-- The Cartan subalgebra `𝔱_ℤ ⊆ 𝔤_ℤ` of the Chevalley `ℤ`-form: the `ℤ`-span of the `h_i`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root …*, p. 7.
Catalogue: rt-def-chevalley-z-form-semisimple-lie-algebra. -/
def chevalleyCartanZForm : LieSubalgebra ℤ (chevalleyZForm b) :=
  (GeckConstruction.cartanSubalgebra b).comap (chevalleyZForm b).incl

/-- The ring `S = S(𝔱_ℤ)`, the symmetric algebra over `ℤ` of the Cartan subalgebra `𝔱_ℤ`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root …*, p. 7.
Catalogue: rt-def-chevalley-z-form-semisimple-lie-algebra. -/
abbrev chevalleySymmetricAlgebra : Type _ :=
  SymmetricAlgebra ℤ (chevalleyCartanZForm b)

end RootPairing

namespace LieAlgebra

variable (K : Type*) {L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The parabolic subalgebra `𝔭 = ⊕_{n ≥ 0} 𝔤_n` of the grading element `z`.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §5.6.5, unnumbered, prose, p. 162.
Catalogue: rt-con-parabolic-subalgebra-associated-partial-flag-variety. -/
def gradedParabolic [CharZero K] (z : L) : Submodule K L :=
  ⨆ n : ℕ, Module.End.eigenspace (ad K L z) (n : K)

/-- The complement `𝔫 = ⊕_{n < 0} 𝔤_n` of the parabolic `𝔭` of `z`, spanned by root vectors.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §5.6.5, unnumbered, prose, p. 162.
Catalogue: rt-con-parabolic-subalgebra-associated-partial-flag-variety. -/
def gradedOppositeNilradical [CharZero K] (z : L) : Submodule K L :=
  ⨆ n : ℕ, Module.End.eigenspace (ad K L z) (-((n : K) + 1))

/-- The Levi subalgebra `𝔪 = 𝔤_0` (the centraliser of `z`) of the parabolic `𝔭` of `z`.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §6.3.2, formula (6.3-1), p. 184.
Catalogue: rt-con-levi-decomposition-parabolic-subalgebra. -/
def gradedLevi [CharZero K] (z : L) : Submodule K L :=
  Module.End.eigenspace (ad K L z) 0

/-- The nilpotent radical `𝔯 = ⊕_{n > 0} 𝔤_n` of the parabolic `𝔭 = 𝔪 ⊕ 𝔯` of `z`.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §6.3.2, formula (6.3-1), p. 184.
Catalogue: rt-con-levi-decomposition-parabolic-subalgebra. -/
def gradedNilradical [CharZero K] (z : L) : Submodule K L :=
  ⨆ n : ℕ, Module.End.eigenspace (ad K L z) ((n : K) + 1)

/-- The abelian summand `𝔪_0` of `𝔪 = (𝔪_1 + ⋯ + 𝔪_s) + 𝔪_0`: the centre of the Levi `𝔪`.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §6.3.2, formula (6.3-1), p. 184.
Catalogue: rt-con-levi-decomposition-parabolic-subalgebra. -/
def gradedLeviCenter [CharZero K] (z : L) : Submodule K L :=
  gradedLevi K z ⊓ ⨅ y ∈ gradedLevi K z, LinearMap.ker (ad K L y)

variable {K}

/-- The open `B`-orbit `O ⊆ 𝔤/𝔟`: classes of `x` invariant under `𝔫` (`⁅𝔫, x⁆ ⊆ 𝔟`) whose
`-α_i`-components are all nonzero, i.e. `κ(x, e_i) ≠ 0` for the simple root vectors `e_i`.
See more: Frenkel–Gaitsgory, *Local geometric Langlands correspondence …*, §1.1, p. 14.
Catalogue: rt-con-open-b-orbit-o-g-b. -/
def openBorelOrbit (𝔟 𝔫 : Submodule K L) (κ : L →ₗ[K] L →ₗ[K] K) (e : ι → L) : Set (L ⧸ 𝔟) :=
  𝔟.mkQ '' {x | (∀ y ∈ 𝔫, ⁅y, x⁆ ∈ 𝔟) ∧ ∀ i, κ x (e i) ≠ 0}

/-- The open `B`-orbit `O ⊆ [𝔫,𝔫]^⊥/𝔟 ⊆ 𝔤/𝔟`: classes of `x ⊥ [𝔫,𝔫]` (for `κ`) whose projection
to each line `𝔫_{-α_i}` is nonzero, i.e. `κ(x, e_i) ≠ 0`; it is an `H`-torsor.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §4.2.1, unnumbered, p. 108.
Catalogue: rt-con-open-b-orbit-o-n-n-perp-b-h-torsor. -/
def openBorelOrbitPerp (𝔟 𝔫 : Submodule K L) (κ : L →ₗ[K] L →ₗ[K] K) (e : ι → L) :
    Set (L ⧸ 𝔟) :=
  𝔟.mkQ '' {x | (∀ y ∈ 𝔫, ∀ y' ∈ 𝔫, κ x ⁅y, y'⁆ = 0) ∧ ∀ i, κ x (e i) ≠ 0}

end LieAlgebra

namespace FlagVariety

variable {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]

/-- The partial Grothendieck resolution `𝔤̃_P`: pairs `(gP, x)` with `x ∈ Ad(g)𝔭`; its moment map
`μ_P` is `Prod.snd`. For `P = B` it is the Grothendieck–Springer resolution `𝔤̃`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, p. 3, prose.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra
in prime characteristic*, §4.1.2.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra
in prime characteristic*, §0, prose, p. 3.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, formula (10.4-5), p. 340.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §10.5.3, unnumbered, p. 377.
Catalogue: rt-def-springer-fiber. -/
def grothendieckResolution (P : Subgroup G) (𝔭 : Set 𝔤) : Set (FlagVariety P × 𝔤) :=
  {q | q.2 ∈ subalgebraAt 𝔭 q.1}

/-- The Springer fibre `P_e = μ_P⁻¹(e)`: the points `gP` with `e ∈ Ad(g)𝔭`. For `P = B` the
classical Springer fibre, the variety of Borel subalgebras containing `e`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, p. 3, prose.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
prime characteristic*, §4.1.2.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
prime characteristic*, §0, prose, p. 3.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, formula (10.4-5), p. 340.
See more: Frenkel, *Langlands Correspondence for Loop Groups*, §10.5.3, unnumbered, p. 377.
Catalogue: rt-def-springer-fiber. -/
def springerFiber (P : Subgroup G) (𝔭 : Set 𝔤) (e : 𝔤) : Set (FlagVariety P) :=
  {y | (y, e) ∈ grothendieckResolution P 𝔭}

variable {B P : Subgroup G} {𝔟 𝔭 : Set 𝔤}

/-- The projection `π_P : 𝔤̃ → 𝔤̃_P`, `(gB, x) ↦ (gP, x)`, for `B ≤ P` and `𝔟 ⊆ 𝔭`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §3, p. 38.
Catalogue: rt-con-projection-p-g-g-p-full-partial-grothendieck-resolution-base. -/
def grothendieckProjection (hBP : B ≤ P) (h𝔟 : 𝔟 ⊆ 𝔭) :
    grothendieckResolution B 𝔟 → grothendieckResolution P 𝔭 := fun q =>
  ⟨(Subgroup.quotientMapOfLE hBP q.1.1, q.1.2), by
    obtain ⟨g, hg, hx⟩ := q.2
    exact ⟨g, by rw [← hg, Subgroup.quotientMapOfLE_apply_mk], h𝔟 hx⟩⟩

/-- The base change `𝔤̃_{P,S} = S ×_𝔤 𝔤̃_P` of `𝔤̃_P` along `f : S → 𝔤`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §3, p. 38.
Catalogue: rt-con-projection-p-g-g-p-full-partial-grothendieck-resolution-base. -/
def grothendieckBaseChange {S : Type*} (f : S → 𝔤) (P : Subgroup G) (𝔭 : Set 𝔤) :
    Set (S × (FlagVariety P × 𝔤)) :=
  {q | q.2 ∈ grothendieckResolution P 𝔭 ∧ f q.1 = q.2.2}

/-- The base change `π_P^S : 𝔤̃_S → 𝔤̃_{P,S}` of `π_P` along `f : S → 𝔤`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §3, p. 38.
Catalogue: rt-con-projection-p-g-g-p-full-partial-grothendieck-resolution-base. -/
def grothendieckProjectionBaseChange {S : Type*} (f : S → 𝔤) (hBP : B ≤ P) (h𝔟 : 𝔟 ⊆ 𝔭) :
    grothendieckBaseChange f B 𝔟 → grothendieckBaseChange f P 𝔭 := fun q =>
  ⟨(q.1.1, grothendieckProjection hBP h𝔟 ⟨q.1.2, q.2.1⟩),
    (grothendieckProjection hBP h𝔟 ⟨q.1.2, q.2.1⟩).2, q.2.2⟩

/-- The map `C → G/P`, `a ↦ 𝔭_a`, on the orbit `C = G·e`: `Ad(g)e ↦ gP`, for `G_e ≤ P`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §2.10.3, p. 50.
Catalogue: rt-con-map-c-g-p-fiber-p. -/
noncomputable def ofOrbit {e : 𝔤} (hP : MulAction.stabilizer G e ≤ P) :
    MulAction.orbit G e → FlagVariety P :=
  fun a => Subgroup.quotientMapOfLE hP (MulAction.orbitEquivQuotientStabilizer G e a)

/-- The Springer fibre `B_χ^O` over a base ring `O` at `x_O ∈ 𝔤_O ⊆ 𝔤𝔩_n(O)`, by its points with
values in an `O`-algebra `A` that is a field: the `gB(A)`, `g ∈ G(A)` (via `ρ : G(A) → GL_n(A)`),
with `Ad(g)⁻¹ x_A ∈ 𝔟_A = A ⊗ 𝔟_O`. `A` is a field because there `(G/B)(A) = G(A)/B(A)` and the
points of `μ⁻¹(x_O)` are those of its reduced part `B_χ^O`; over a reduced ring with nontrivial
Picard group (`ℤ[√-5]`) the image of `G(A)` misses `A`-points of `B_χ^O`.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules …*, §7.1.4.
Catalogue: rt-con-springer-fiber-discrete-valuation-ring-o. -/
def springerFiberOver {O A n : Type*} [CommRing O] [Field A] [Algebra O A]
    [Fintype n] [DecidableEq n] (ρ : G →* Matrix.GeneralLinearGroup n A) (B : Subgroup G)
    (𝔟 : Submodule O (Matrix n n O)) (x : Matrix n n O) : Set (FlagVariety B) :=
  {y | ∃ g : G, (g : FlagVariety B) = y ∧
    ((ρ g)⁻¹).val * x.map (algebraMap O A) * (ρ g).val ∈
      Submodule.span A ((fun m : Matrix n n O => m.map (algebraMap O A)) '' (𝔟 : Set _))}

end FlagVariety

namespace Representation

variable {k Γ W V : Type*} [CommRing k] [Group Γ] [Monoid W] [AddCommGroup V] [Module k V]

/-- The modified action `ψ` of `Γ•` on `H^•(B_e) = V`: `η` on `Γ = ker ε`, and `σ(w₀) ∘ η` on
`Γ• ∖ Γ`, where `σ` is the Springer action of `W` and `w₀` the longest element.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, p. 85.
Catalogue: rt-con-modified-action-cohomology-springer-fiber. -/
def springerModifiedAction (η : Representation k Γ V) (ε : Γ →* ℤˣ) (σ : Representation k W V)
    (w₀ : W) (hw₀ : w₀ * w₀ = 1) (hη : ∀ γ, Commute (σ w₀) (η γ)) : Representation k Γ V where
  toFun γ := if ε γ = 1 then η γ else σ w₀ * η γ
  map_one' := by simp only [map_one, ↓reduceIte]
  map_mul' g h := by
    have hs : σ w₀ * σ w₀ = 1 := by rw [← map_mul, hw₀, map_one]
    obtain hg | hg := Int.units_eq_one_or (ε g) <;> obtain hh | hh := Int.units_eq_one_or (ε h) <;>
      simp only [map_mul, hg, hh, mul_one, mul_neg, neg_neg, show (-1 : ℤˣ) ≠ 1 by decide,
        ↓reduceIte]
    · rw [← mul_assoc, ← mul_assoc, (hη g).eq]
    · rw [mul_assoc]
    · rw [mul_assoc, ← mul_assoc (η g), ← (hη g).eq, ← mul_assoc, ← mul_assoc, hs, one_mul]

end Representation
