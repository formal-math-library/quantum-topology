import Canon.RepresentationTheory.FiniteGroup.PerfectIsometry
import Canon.RepresentationTheory.FiniteReductive.Automorphism
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Torus
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Variety
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Deligne–Lusztig theory of finite reductive groups

For a connected reductive group `G` with a Frobenius endomorphism `F`, the complexes of the cohomology
of the Deligne–Lusztig varieties, the unipotent characters and the Lusztig series of the finite group
`G^F`, and the data of the Jordan decomposition of its characters and blocks.
-/

noncomputable section

open CategoryTheory MonoidAlgebra HopfAlgebra ComplementaryLemmas

universe u

section Complex

open ComplementaryLemmas.DeligneLusztig

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A complex of representations of `Γ = G^F × (L^F)ᵒᵖ` for the cohomology with compact support
`RΓ_c(X, Λ)` of the Deligne–Lusztig variety `X = {x | x⁻¹ F(x) ∈ U}`, where `U` is the unipotent radical
of a parabolic subgroup of `G = Spec H` with the `F`-stable Levi subgroup `L`. It is bounded, its terms
are direct summands of permutation modules with the stabilisers of points of `X`, and it is
quasi-isomorphic to `RΓ_c(X, Λ)` as a complex of `Λ[Γ]`-modules. The coefficients are killed by a power
of a prime number other than the characteristic; `ℓ`-adic coefficients, a limit of such ones, are left
out.

See more: Bonnafé–Dat–Rouquier, Derived categories and Deligne-Lusztig varieties II, arXiv:1511.04714,
§1 and Appendix A (after Deligne–Lusztig, 1976) -/
structure MonoidHom.DeligneLusztigComplex (F : Points k H k →* Points k H k)
    {U L : Subgroup (Points k H k)} (hU : L ≤ Subgroup.normalizer (U : Set (Points k H k)))
    (Λ : Type u) [CommRing Λ] where
  /-- The complex of representations. -/
  complex : CochainComplex (Rep.{u} Λ (ActingGroup F L)) ℤ
  /-- It is a bounded complex of summands of permutation modules. -/
  isPermutation : IsPermutationComplex F U L complex
  /-- It is quasi-isomorphic to the cohomology of the variety. -/
  cohomology : ComputesCohomology F hU complex

/-- The alternating sum of the traces on the terms of the complex, for coefficients in a field. -/
def MonoidHom.DeligneLusztigComplex.lefschetzCharacter {F : Points k H k →* Points k H k}
    {U L : Subgroup (Points k H k)} {hU : L ≤ Subgroup.normalizer (U : Set (Points k H k))}
    {K : Type u} [Field K] (X : F.DeligneLusztigComplex hU K) (γ : ActingGroup F L) : K :=
  ∑ᶠ i : ℤ, ((i.negOnePow : ℤ) : K) * LinearMap.trace K (X.complex.X i) ((X.complex.X i).ρ γ)

end Complex

section HarishChandra

variable {G : Type u} [Group G] (K : Type*) [Field K] [Fintype G] (U L : Subgroup G)

/-- The character `(g, l) ↦ #{x U ∈ G / U | x⁻¹ g x l ∈ U}` of `G × L` on the functions on `G / U`. -/
def harishChandraCharacter (gl : G × L) : K :=
  (Nat.card U : K)⁻¹ * Nat.card {x : G // x⁻¹ * gl.1 * x * gl.2 ∈ U}

open scoped Classical in
/-- Harish-Chandra induction from the functions on `L` to those on `G`, for `P = U L`. -/
def harishChandraInduction : (L → K) →ₗ[K] (G → K) :=
  bimoduleInduction (harishChandraCharacter K U L)

/-- Harish-Chandra restriction from the functions on `G` to those on `L`, for `P = U L`. -/
def harishChandraRestriction : (G → K) →ₗ[K] (L → K) :=
  bimoduleInduction fun lg : L × G => harishChandraCharacter K U L (lg.2, lg.1)

/-- The alternating sum `∑ (-1)^|I| R_{L_I} ∘ *R_{L_I}` over the sets `I` of simple reflections. -/
def alvisCurtisDuality {S : Type*} [Fintype S] (L U : Finset S → Subgroup G) :
    (G → K) →ₗ[K] (G → K) :=
  ∑ I : Finset S, ((-1 : K) ^ I.card) •
    (harishChandraInduction K (U I) (L I) ∘ₗ harishChandraRestriction K (U I) (L I))

end HarishChandra

variable {K : Type u} [Field K]

/-- The irreducible characters with a multiplicity other than `0` in the class function `ψ`. -/
def irreducibleConstituents {Γ : Type u} [Group Γ] [Finite Γ] (ψ : Γ → K) : Set (Γ → K) :=
  letI := Fintype.ofFinite Γ
  {χ | (∃ V : FDRep K Γ, Representation.IsIrreducible V.ρ ∧ V.character = χ) ∧
    classFunctionInner χ ψ ≠ 0}

/-- The irreducible constituents of the images under `R` of the functions in `A`. -/
def inducedConstituents {Γ H : Type u} [Group Γ] [Finite Γ] (R : (H → K) →ₗ[K] (Γ → K))
    (A : Set (H → K)) : Set (Γ → K) :=
  ⋃ a ∈ A, irreducibleConstituents (R a)

/-- The sum of the central idempotents of the irreducible characters in `E`. -/
def MonoidAlgebra.seriesIdempotent {Γ : Type*} [Group Γ] [Fintype Γ] (E : Set (Γ → K)) :
    MonoidAlgebra K Γ :=
  ∑ᶠ χ ∈ E, ∑ g, single g (χ 1 / Fintype.card Γ * χ g⁻¹)

section Datum

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y]

/-- Two connected reductive groups `𝒢` and `𝒢'` with Frobenius endomorphisms in duality, and the
choices that match the semisimple elements of the finite group of `𝒢'` with the characters of the finite
maximal tori of `𝒢`: a homomorphism of `ℚ` onto the roots of unity of `k`, which identifies them with the
part of `ℚ/ℤ` prime to the characteristic, and an embedding of them in `K`. The Lusztig series and the
unipotent characters are formed with all `F`-stable maximal tori, so no family of tori is chosen.

See more: Bonnafé, Sur les caractères des groupes réductifs finis à centre non connexe,
arXiv:math/0504078, §1.B, §1.G, §2.D (after Deligne–Lusztig, 1976) -/
structure DeligneLusztigDatum (𝒢 : ReductiveGroupWithFrobenius k H ι X Y)
    (𝒢' : ReductiveGroupWithFrobenius k H' ι Y X) (K : Type u) [Field K] [IsAlgClosed K]
    [CharZero K] where
  /-- Stable maximal tori of the two groups in duality. -/
  dualTori : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y
  /-- The map `ℚ → k^×` onto the roots of unity. -/
  root : Multiplicative ℚ →* k
  /-- Its kernel consists of the rational numbers whose denominator is a power of `char k`. -/
  root_eq_one_iff : ∀ r : ℚ, root (.ofAdd r) = 1 ↔ ∃ (n : ℕ) (m : ℤ), (ringChar k : ℚ) ^ n * r = m
  /-- The map `k^× → K^×`. -/
  embedding : k →*₀ K
  /-- It is injective on the roots of unity. -/
  eq_one_of_embedding : ∀ a, IsOfFinOrder a → embedding a = 1 → a = 1

namespace DeligneLusztigDatum

variable {𝒢 : ReductiveGroupWithFrobenius k H ι X Y} {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X}
  {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (D : DeligneLusztigDatum 𝒢 𝒢' K)

/-- For the dual tori `P`, the restriction of the character `θ` of `M^F` to `T^F` corresponds to the
element `s` of `T*^F`: for some character `x` of `T` and some rational cocharacter `v` of `T*` with
`F(v) - v = x`, the restriction of `θ` is that of `x`, and `s` is the value of `v`. -/
def IsDualAt (P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y) {M : Subgroup (Points k H k)}
    (θ : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ)
    (s : Points k H' k) : Prop :=
  ∃ (x : X) (v : Y →+ ℚ), (∀ y, v (P.frobenius' y) - v y = P.splitting.rootDatum.toLinearMap x y) ∧
    (∀ (g : M.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))) t,
      P.point t = g → θ g = D.embedding (t (.ofAdd x))) ∧
    s = P.point' (D.root.comp v.toMultiplicative)

/-- The character `θ` of the finite torus `T^F` corresponds to the element `s` of the finite torus
`T*^F` of the dual group. -/
def IsDual (T : FrobeniusTorus 𝒢.frobenius) (θ : T.fixed →* Kˣ) (T' : FrobeniusTorus 𝒢'.frobenius)
    (s : Points k H' k) : Prop :=
  ∃ P, D.dualTori.IsConj P ⊤ ⊤ ∧ Set.range P.point = T.torus ∧ Set.range P.point' = T'.torus ∧
    D.IsDualAt P θ s

/-- The unipotent characters of `G^F`: the irreducible constituents of the `R_T^G(1)` for all
`F`-stable maximal tori `T`. -/
def unipotentCharacters (φ : H →ₐc[k] H) (K : Type u) [Field K]
    [Finite ((pointsEnd φ k).eqLocus (MonoidHom.id _))] :
    Set ((pointsEnd φ k).eqLocus (MonoidHom.id _) → K) :=
  {χ | ∃ T : FrobeniusTorus φ, χ ∈ irreducibleConstituents (T.induction K fun _ => 1)}

variable [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))]

/-- The Lusztig series `E(G^F, s)` of a class of semisimple elements of `G*^F`: the irreducible
constituents of the `R_T^G(θ)` for which `(T, θ)` corresponds to an element of the class. -/
def lusztigSeries (s : ConjClasses ((pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _))) :
    Set ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _) → K) :=
  {χ | ∃ T θ T' t, D.IsDual T θ T' (t : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) ∧
    ConjClasses.mk t = s ∧ χ ∈ irreducibleConstituents (T.induction K fun g => θ g)}

/-- The union `E_ℓ(G^F, s)` of the series of the products of `s` with the `ℓ`-elements that commute
with it. -/
def ellSeries (ℓ : ℕ) (s : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) :
    Set ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _) → K) :=
  {χ | ∃ t, Commute s t ∧ (∃ n, orderOf t = ℓ ^ n) ∧ χ ∈ D.lusztigSeries (ConjClasses.mk (s * t))}

/-- The block idempotent `b` of `O[G^F]` is unipotent: its characters lie in `E_ℓ(G^F, 1)`. -/
def IsUnipotentBlock (ℓ : ℕ) (O : Subring K)
    (b : MonoidAlgebra O ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))) : Prop :=
  letI := Fintype.ofFinite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))
  IsBlockIdempotent b ∧
    mapRingHom _ O.subtype b * seriesIdempotent (D.ellSeries ℓ 1) = mapRingHom _ O.subtype b

end DeligneLusztigDatum

/-- The restriction of `F'` to the centraliser of a fixed element `s`. -/
def MonoidHom.centralizerRestrict {G' : Type*} [Group G'] (F' : G' →* G')
    (s : F'.eqLocus (MonoidHom.id G')) :
    Subgroup.centralizer {(s : G')} →* Subgroup.centralizer {(s : G')} :=
  (F'.comp (Subgroup.centralizer {(s : G')}).subtype).codRestrict (Subgroup.centralizer {(s : G')})
    fun c => Subgroup.mem_centralizer_singleton_iff.2 <| by
      have hs : F' s = s := s.2
      have hc : (c : G') * s = s * c := Subgroup.mem_centralizer_singleton_iff.1 c.2
      change F' c * s = s * F' c
      calc F' c * s = F' (c * s) := by rw [map_mul, hs]
        _ = F' (s * c) := by rw [hc]
        _ = s * F' c := by rw [map_mul, hs]

namespace ComplementaryLemmas

variable (φ : H →ₐc[k] H) (s : (pointsEnd φ k).eqLocus (MonoidHom.id _)) (K : Type u) [Field K]
  [Finite (((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _))]

/-- The class function `R_T^C(1)` of `C^F` for the centraliser `C` of an element `s` of `T^F`. -/
def centralizerInduction (T : FrobeniusTorus φ) :
    ((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _) → K :=
  deligneLusztigInduction ((pointsEnd φ k).centralizerRestrict s) (T.radical.subgroupOf _)
    (T.torus.subgroupOf _) K fun _ => 1

/-- The unipotent characters of `C^F` for the centraliser `C` of a semisimple element `s` of `G^F`: the
irreducible constituents of the `R_T^C(1)` for all `F`-stable maximal tori `T` that contain `s`. If `C`
is not connected, these are the constituents of the characters induced from the unipotent characters
of its identity component. -/
def centralizerUnipotentCharacters :
    Set (((pointsEnd φ k).centralizerRestrict s).eqLocus (MonoidHom.id _) → K) :=
  {χ | ∃ T : FrobeniusTorus φ, (s : Points k H k) ∈ T.torus ∧
    χ ∈ irreducibleConstituents (centralizerInduction φ s K T)}

end ComplementaryLemmas

variable {𝒢 : ReductiveGroupWithFrobenius k H ι X Y} {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X}
  {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] (D : DeligneLusztigDatum 𝒢 𝒢' K)

/-- A Jordan decomposition of the characters in the Lusztig series of a semisimple element `s` of the
dual group: a bijection from the unipotent characters of the centraliser `C` of `s` to the series, which
respects the multiplicities in the Deligne–Lusztig characters. If `(T, θ)` corresponds to `s` in the
dual torus `T*`, then the multiplicity of the image of `χ` in `R_T^G(θ)` is, up to one sign for the whole
series, that of `χ` in `R_T*^C(1)`.

Original citation: Lusztig, Characters of reductive groups over a finite field.
See more: Srinivasan–Vinroot, Jordan decomposition and real-valued characters of finite reductive groups
with connected center, arXiv:1408.1910, §3, (3.1)-(3.2); Malle–Späth, Characters of odd degree,
arXiv:1506.07690. -/
structure DeligneLusztigDatum.JordanDecomposition
    [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))]
    (s : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _))
    [Finite (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))] where
  /-- The bijection. -/
  toEquiv : centralizerUnipotentCharacters 𝒢'.frobenius s K ≃ D.lusztigSeries (ConjClasses.mk s)
  /-- The sign of the series. -/
  sign : ℤˣ
  /-- The multiplicities in the Deligne–Lusztig characters agree up to the sign. -/
  multiplicity :
    letI := Fintype.ofFinite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))
    letI := Fintype.ofFinite
      (((pointsEnd 𝒢'.frobenius k).centralizerRestrict s).eqLocus (MonoidHom.id _))
    ∀ T θ T', D.IsDual T θ T' s → ∀ χ,
      classFunctionInner (toEquiv χ).1 (T.induction K fun g => θ g) =
        ((sign : ℤ) : K) * classFunctionInner χ.1 (centralizerInduction 𝒢'.frobenius s K T')

/-- The data of the Jordan decomposition for a semisimple element `s` of the finite group of the dual
group `G*` whose order is prime to `ℓ` and whose centraliser is a Levi subgroup `L*` of `G*`: the
`F`-stable Levi subgroup `L` of `G` dual to `L*`, and the linear character of `L^F` dual to `s`. Duality
of the Levi subgroups means that they contain maximal tori in duality, for which the roots of `L` are the
coroots of `L*`; the character is trivial on the unipotent elements, and it corresponds to `s` on every
`F`-stable maximal torus of `L`.

See more: Bonnafé–Rouquier, Catégories dérivées et variétés de Deligne–Lusztig, 11.1 -/
structure JordanDecompositionData (ℓ : ℕ)
    (s : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) where
  /-- The order of `s` is prime to `ℓ`. -/
  isPRegular : IsPRegular ℓ s
  /-- The Levi subgroup `L`. -/
  levi : Subgroup (Points k H k)
  /-- The linear character of `L^F`. -/
  linearCharacter : levi.subgroupOf ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) →* Kˣ
  /-- It is trivial on the unipotent elements. -/
  apply_unipotent : ∀ g, (∃ n : ℕ, g ^ ringChar k ^ n = 1) → linearCharacter g = 1
  /-- The centraliser of `s` is a Levi subgroup dual to `L`, and the character is dual to `s`. -/
  isDual : ∃ (P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y) (y : Y) (x : X),
    D.dualTori.IsConj P ⊤ ⊤ ∧ levi = P.levi y ∧
      Subgroup.centralizer {(s : Points k H' k)} = P.levi' x ∧
      (∀ i, P.splitting.rootDatum.toLinearMap (P.splitting.rootDatum.root i) y = 0 ↔
        P.splitting.rootDatum.toLinearMap x (P.splitting.rootDatum.coroot i) = 0) ∧
      ∀ Q, P.IsConj Q levi (Subgroup.centralizer {(s : Points k H' k)}) →
        D.IsDualAt Q linearCharacter s

end Datum

section Cotangent

variable {G : Type u} [Group G] {k 𝔤 : Type*} [Field k] [AddCommGroup 𝔤] [Module k 𝔤] (Ad : Representation k G 𝔤)

/-- The pairs of a coset `g P` and a linear form on `𝔤` that vanishes on `Ad(g) 𝔭`. -/
def Representation.cotangentFlag (P : Subgroup G) (𝔭 : Submodule k 𝔤) :
    Set ((G ⧸ P) × Module.Dual k 𝔤) :=
  {xξ | ∀ g : G, (g : G ⧸ P) = xξ.1 → ∀ y ∈ 𝔭, xξ.2 (Ad g y) = 0}

variable {B P : Subgroup G} (hBP : B ≤ P) {𝔟 𝔭 : Submodule k 𝔤}

/-- The pairs of a coset `g B` and a linear form on `𝔤` that vanishes on `Ad(g) 𝔭`, for `B ≤ P`. -/
def Representation.cotangentFlagFibre (𝔭 : Submodule k 𝔤) : Set ((G ⧸ B) × Module.Dual k 𝔤) :=
  {xξ | (Subgroup.quotientMapOfLE hBP xξ.1, xξ.2) ∈ Ad.cotangentFlag P 𝔭}

/-- The projection of these pairs to those over `G / P`. -/
def Representation.cotangentFlagFibre.fst (xξ : Ad.cotangentFlagFibre hBP 𝔭) :
    Ad.cotangentFlag P 𝔭 := ⟨(Subgroup.quotientMapOfLE hBP xξ.1.1, xξ.1.2), xξ.2⟩

/-- The inclusion of these pairs in those of a smaller `𝔟`. -/
def Representation.cotangentFlagFibre.incl (h𝔟 : 𝔟 ≤ 𝔭) (xξ : Ad.cotangentFlagFibre hBP 𝔭) :
    Ad.cotangentFlag B 𝔟 :=
  ⟨xξ.1, fun g hg y hy => xξ.2 g (by rw [← hg, Subgroup.quotientMapOfLE_apply_mk]) y (h𝔟 hy)⟩

end Cotangent

section Character

variable {N H J k : Type*} [Group N] [Group H] [Fintype J] [AddCommGroup k]

/-- The product of the classes of the `x_s(v_s)` in the abelianisation. -/
def rootCoordinates (x : J → Multiplicative k →* H) :
    Multiplicative (J → k) →* Abelianization H where
  toFun v := ∏ s, Abelianization.of (x s (.ofAdd (v.toAdd s)))
  map_one' := by simp only [toAdd_one, Pi.zero_apply, ofAdd_zero, map_one, Finset.prod_const_one]
  map_mul' v w := by
    simp only [toAdd_mul, Pi.add_apply, ofAdd_add, map_mul, Finset.prod_mul_distrib]

/-- The sum of the coordinates of the class of `h` for an element `(n, h)`. -/
def SemidirectProduct.sumCoordinates (φ : H →* MulAut N) (x : J → Multiplicative k →* H)
    (hx : Function.Bijective (rootCoordinates x)) : N ⋊[φ] H →* Multiplicative k :=
  (AddMonoidHom.toMultiplicative (∑ s, Pi.evalAddMonoidHom (fun _ : J => k) s)).comp
    ((MulEquiv.ofBijective _ hx).symm.toMonoidHom.comp
      ((Abelianization.of).comp SemidirectProduct.rightHom))

end Character
