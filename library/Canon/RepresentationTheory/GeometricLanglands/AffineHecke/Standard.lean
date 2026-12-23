import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.FreeMonodromic
import Canon.RepresentationTheory.Hecke.Bernstein
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Rep.Basic

universe v u w

noncomputable section

open CategoryTheory Opposite Limits

namespace CategoryTheory

/-- The setting of the standard objects, a triangulated category `D` of sheaves on a space `X` with
strata `X_i`: a triangulated category of sheaves on each stratum, and triangulated functors (exact,
commuting with the cohomological shift of `D` and of the stratum) `j_{i!} ⊣ j_i^!`, `j_i^* ⊣ j_{i*}`
with `j_{i!}`, `j_{i*}` fully faithful, `j_i` locally closed (`j_i^* j_{i!} ≅ 𝟭 ≅ j_i^! j_{i*}`),
disjoint strata (`j_{i'}^* j_{i!} = 0 = j_{i'}^! j_{i*}`, `i ≠ i'`), and strata covering
(`j_i^* K = 0 ∀ i ⇒ K = 0`). This is an auxiliary list of the formal properties that the standard
objects use, and no notion of the source, which works with the `ℓ`-adic sheaves on `Fℓ` and its
`I`-orbits. No closure order on the strata is recorded. For a closed stratum and its open complement
the list amounts to a recollement, `CategoryTheory.Triangulated.Recollement`.
Used for: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1.
Catalogue: rt-def-standard-costandard-objects. -/
structure StratifiedCategory (ι : Type*) (D : Type u) [Category.{v} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] where
  /-- The category of sheaves on the stratum `X_i`. -/
  Stratum : ι → Type u
  [category : ∀ i, Category.{v} (Stratum i)]
  [preadditive : ∀ i, Preadditive (Stratum i)]
  [hasZeroObject : ∀ i, HasZeroObject (Stratum i)]
  [hasShift : ∀ i, HasShift (Stratum i) ℤ]
  [additive_shiftFunctor : ∀ i (n : ℤ), (shiftFunctor (Stratum i) n).Additive]
  [pretriangulated : ∀ i, Pretriangulated (Stratum i)]
  [isTriangulated : ∀ i, IsTriangulated (Stratum i)]
  /-- `j_{i!}`. -/ lowerShriek (i : ι) : Stratum i ⥤ D
  /-- `j_i^!`. -/ upperShriek (i : ι) : D ⥤ Stratum i
  /-- `j_i^*`. -/ upperStar (i : ι) : D ⥤ Stratum i
  /-- `j_{i*}`. -/ lowerStar (i : ι) : Stratum i ⥤ D
  /-- `j_{i!}(A[n]) ≅ (j_{i!} A)[n]`. -/
  [commShift_lowerShriek : ∀ i, (lowerShriek i).CommShift ℤ]
  /-- `j_i^!(K[n]) ≅ (j_i^! K)[n]`. -/
  [commShift_upperShriek : ∀ i, (upperShriek i).CommShift ℤ]
  /-- `j_i^*(K[n]) ≅ (j_i^* K)[n]`. -/
  [commShift_upperStar : ∀ i, (upperStar i).CommShift ℤ]
  /-- `j_{i*}(A[n]) ≅ (j_{i*} A)[n]`. -/
  [commShift_lowerStar : ∀ i, (lowerStar i).CommShift ℤ]
  /-- `j_{i!} ⊣ j_i^!`. -/ adjShriek (i : ι) : lowerShriek i ⊣ upperShriek i
  /-- `j_i^* ⊣ j_{i*}`. -/ adjStar (i : ι) : upperStar i ⊣ lowerStar i
  /-- `j_{i!}` and `j_i^!` are exact, and adjoint compatibly with the shift. -/
  [isTriangulated_adjShriek : ∀ i, (adjShriek i).IsTriangulated]
  /-- `j_i^*` and `j_{i*}` are exact, and adjoint compatibly with the shift. -/
  [isTriangulated_adjStar : ∀ i, (adjStar i).IsTriangulated]
  /-- `j_{i!}` is fully faithful. -/ isIso_unit (i : ι) : IsIso (adjShriek i).unit
  /-- `j_{i*}` is fully faithful. -/ isIso_counit (i : ι) : IsIso (adjStar i).counit
  /-- `j_i^* j_{i!} ≅ 𝟭` (`j_i` is a locally closed embedding). -/
  lowerShriekCompUpperStarIso (i : ι) : lowerShriek i ⋙ upperStar i ≅ 𝟭 (Stratum i)
  /-- `j_i^! j_{i*} ≅ 𝟭` (`j_i` is a locally closed embedding). -/
  lowerStarCompUpperShriekIso (i : ι) : lowerStar i ⋙ upperShriek i ≅ 𝟭 (Stratum i)
  /-- `j_{i'}^* j_{i!} = 0` for `i ≠ i'`. -/
  isZero_upperStar_lowerShriek {i i' : ι} (h : i ≠ i') (A : Stratum i) :
    IsZero ((upperStar i').obj ((lowerShriek i).obj A))
  /-- `j_{i'}^! j_{i*} = 0` for `i ≠ i'`. -/
  isZero_upperShriek_lowerStar {i i' : ι} (h : i ≠ i') (A : Stratum i) :
    IsZero ((upperShriek i').obj ((lowerStar i).obj A))
  /-- The strata cover `X`. -/
  isZero_of_upperStar (K : D) : (∀ i, IsZero ((upperStar i).obj K)) → IsZero K

attribute [instance] StratifiedCategory.category StratifiedCategory.hasShift

namespace StratifiedCategory

variable {ι : Type*} {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (S : StratifiedCategory ι D)
  {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : ι → W)

/-- The standard object `j_{i!}(L_i[ℓ(e i)])`; for the `I`-orbits (`e = id`, `L_w = ℚ_ℓ`) it is
`j_{w!}`, `dim Fℓ_w = ℓ(w)`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-standard-costandard-objects. -/
def standard (L : ∀ i, S.Stratum i) (i : ι) : D :=
  (S.lowerShriek i).obj ((L i)⟦(cs.length (e i) : ℤ)⟧)

/-- The costandard object `j_{i*}(L_i[ℓ(e i)])`; for the `I`-orbits it is `j_{w*}`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-standard-costandard-objects. -/
def costandard (L : ∀ i, S.Stratum i) (i : ι) : D :=
  (S.lowerStar i).obj ((L i)⟦(cs.length (e i) : ℤ)⟧)

/-- `j^IW_{w!}`, `w ∈ ᶠW`, on the Iwahori–Whittaker orbits: the extension by zero of the rank one
local system `L_w = χ^*L_ψ` on the orbit of `w`, shifted by the dimension of this orbit. The orbit
is the `I`-orbit of `w₀ w`, where `w₀` is the longest element of the finite Weyl group `W_f = W_J`,
so its dimension is `ℓ(w₀ w) = ℓ(w) + ℓ(w₀)`. The page lets `W_f` act from the right and takes the
shortest elements of the cosets `w W_f`; here it acts from the left, and `w ↦ w⁻¹` exchanges them.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
abbrev iwahoriWhittakerStandard (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (S : StratifiedCategory (cs.minRightCosetReps J) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps J) : D :=
  S.standard cs (fun v => cs.parabolicLongestElement J hJ * v) L w

/-- `j^IW_{w*}`, `w ∈ ᶠW`, on the Iwahori–Whittaker orbits: the direct image of the rank one local
system `L_w = χ^*L_ψ` on the orbit of `w`, shifted by the dimension `ℓ(w₀ w) = ℓ(w) + ℓ(w₀)` of this
orbit. As for `iwahoriWhittakerStandard`, the finite Weyl group acts from the left here and from the
right on the page.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
abbrev iwahoriWhittakerCostandard (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (S : StratifiedCategory (cs.minRightCosetReps J) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps J) : D :=
  S.costandard cs (fun v => cs.parabolicLongestElement J hJ * v) L w

variable {k G : Type w} [CommRing k] [CommGroup G]

/-- `Δ_w = j_{w!}(pr_w^* E)[ℓ(w) + r]` on `F̃ℓ_w`, `r = rank G = dim T` for the lattice
`G = X_*(T)` (`dim F̃ℓ_w = ℓ(w) + dim T`; `Module.finrank` is `0` unless `G` is free of finite
rank); with `ι = ᶠW`, `e w = w₀ w` and `pr` twisted by `χ^*L_ψ` it is `Δ^IW_w`. `k` and `G` live in
any universe, independent of `D`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
def freeMonodromicStandard (pr : ∀ i, Rep k G ⥤ S.Stratum i) (i : ι) : D :=
  (S.lowerShriek i).obj (((pr i).obj (Rep.of (Representation.freeProunipotent k G)))⟦
    (cs.length (e i) + Module.finrank ℤ (Additive G) : ℤ)⟧)

/-- `∇_w = j_{w*}(pr_w^* E)[ℓ(w) + r]` on `F̃ℓ_w`, `r = rank G = dim T`; with `ι = ᶠW`,
`e w = w₀ w` and `pr` twisted by `χ^*L_ψ` it is `∇^IW_w`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §2.1, unnumbered.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
def freeMonodromicCostandard (pr : ∀ i, Rep k G ⥤ S.Stratum i) (i : ι) : D :=
  (S.lowerStar i).obj (((pr i).obj (Rep.of (Representation.freeProunipotent k G)))⟦
    (cs.length (e i) + Module.finrank ℤ (Additive G) : ℤ)⟧)

end StratifiedCategory

/-- `∇^μ ∈ Whit*(G)`: an object with `⟨−, ∇^μ⟩ ≅ Hom_{Whit!(G)}(Δ^μ, −)` for the pairing
`⟨−,−⟩ : Whit!(G) × Whit*(G) → Vect`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §1.4.9, unnumbered.
Catalogue: rt-def-costandard-objects-whittaker-category-canonical-pairing. -/
structure WhittakerCostandard (k : Type*) [Ring k] {W₁ W₂ : Type*} [Category.{v} W₁]
    [Preadditive W₁] [Linear k W₁] [Category W₂] (pairing : W₁ ⥤ W₂ ⥤ ModuleCat.{v} k)
    (Δ : W₁) where
  /-- The object `∇^μ`. -/ obj : W₂
  /-- `⟨F, ∇^μ⟩ ≅ Hom(Δ^μ, F)`, naturally in `F`. -/
  iso : pairing.flip.obj obj ≅ (linearCoyoneda k W₁).obj (op Δ)

end CategoryTheory

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `Ξ = T_{w₀}` (`Ξ̂ = T̂_{w₀}`): a family `T` of (free-monodromic) tilting objects at the longest
element `w₀` of the finite Weyl group `W_J`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §5, unnumbered.
Catalogue: rt-not-objects-attached-longest-weyl-group-element. -/
def longestTilting (J : Set B) (hJ : Finite (cs.parabolicSubgroup J)) {C : Type*} (T : W → C) :
    C :=
  T (cs.parabolicLongestElement J hJ)

end CoxeterSystem

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (β : LinearMap.BilinForm K L)
  (hβ : β.lieInvariant L) (hnd : β.Nondegenerate) (Q : Set (LieSubalgebra K L))

/-- `rad q = q ∩ q^⊥` for the nondegenerate invariant form `β` (the two hypotheses): for a
parabolic `q` of a reductive `𝔤` this is the nilpotent radical of `q`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*,
§11.6, unnumbered.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
def nilpotentRadical (_ : β.lieInvariant L) (_ : β.Nondegenerate) (q : LieSubalgebra K L) :
    Submodule K L :=
  q.toSubmodule ⊓ β.orthogonal q.toSubmodule

/-- `g̃_Q = {(q, x) | x ∈ q}`, `q` in the class `Q` of parabolic subalgebras of type `Q`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*,
§11.6, unnumbered.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
def partialGrothendieckSpringer : Set (LieSubalgebra K L × L) := {p | p.1 ∈ Q ∧ p.2 ∈ p.1}

/-- `Ñ_P = {(p, x) | x ∈ rad p}`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*,
§11.6, unnumbered.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
def partialSpringer : Set (LieSubalgebra K L × L) :=
  {p | p.1 ∈ Q ∧ p.2 ∈ nilpotentRadical β hβ hnd p.1}

/-- `Ñ'_Q = {(q, x) | x ∈ rad q + z(q/rad q)}`: `x ∈ q` with `⁅x, y⁆ ∈ rad q` for all `y ∈ q`.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*,
§11.6, unnumbered.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
def partialSpringerCentral : Set (LieSubalgebra K L × L) :=
  {p | p.1 ∈ Q ∧ p.2 ∈ p.1 ∧ ∀ y ∈ p.1, ⁅p.2, y⁆ ∈ nilpotentRadical β hβ hnd p.1}

end LieSubalgebra
