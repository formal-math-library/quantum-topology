import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic.KirbyValue
import Canon.Skein.Representation.ReducedSkein

noncomputable section

open Set LaurentPolynomial QuadraticMap
open scoped Manifold ContDiff TensorProduct
open scoped MatrixGroups

namespace Kauffman

/-- `ω` is DKS's Kirby colour `ω_N = Σ_{i=0}^{(N-3)/2} (-1)^i [i+1] S_i(z)`, read as the standing
`Kauffman.halfKirbyColor` reads it (`(-1)^i [i+1] = ⟨S_i⟩`, the sum over `i < (N - 1) / 2`, so
`ω_1 = 0`): there are bracket values `d i` of `⟨S_i⟩ = ⟨S_i⟩_U` at the standing `0`-framed unknot
(`Kauffman.IsUnknotBracketValue`), `i < (N - 1) / 2`, with `ω = Σ_{i<(N-1)/2} d_i S_i`. Read at every `N`; the printed regime (`N` odd) is a hypothesis of
statements.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
def IsHalfKirbyColor (N : ℕ) (w : Polynomial ℤ[T;T⁻¹]) : Prop :=
  ∃ d : ℕ → ℤ[T;T⁻¹], (∀ i ∈ Finset.range ((N - 1) / 2),
      IsUnknotBracketValue (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)) (d i)) ∧
    w = ∑ i ∈ Finset.range ((N - 1) / 2),
      Polynomial.C (d i) * Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)

end Kauffman

namespace FramedLink

open Kauffman

open scoped Classical in
/-- `v` is a value of `RT^ζ(M, L₀) = ⟨(L_M, ω_N) ∪ L₀⟩ / (⟨U_+, ω_N⟩^{n_+} ⟨U_-, ω_N⟩^{n_-})` at
`A = ζ`, `N = ord(ζ²)`, for `M` the surgery on the components `S` of `L` (linking matrix `Λ`,
`(n_+, n_-)` the signature of `Λ`) and `L₀` the others, coloured `z`: there are a colour `ω` with
`Kauffman.IsHalfKirbyColor N ω`, a multi-bracket value `c` of `L` coloured `ω` on `S` and `z`
elsewhere, and values `cp`, `cn` of `U_±` (`FramedLink.positiveUnknot`,
`FramedLink.negativeUnknot`, as they stand) coloured `ω`, with
`v = c(ζ) / (cp(ζ)^{n_+} cn(ζ)^{n_-})`. The values of `U_±` are asked for even where `n_±` is
`0`. A relation, not a function. Read at every unit `ζ`; `ζ²` of infinite order gives `N=0`, `ω=0`; the printed
regime (primitive `2N`-th root, `N` odd) is for statements. The page prints `⟨U_±⟩` uncoloured
and 'linking matrix of L'; read as `⟨U_±, ω_N⟩` and as the linking matrix of `L_M`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
def IsSO3ReshetikhinTuraevValueAt (L : FramedLink (ℝ × ℝ × ℝ)) (S : Set L.ι)
    (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) (ζ : ℂˣ) (v : ℂ) : Prop :=
  ∃ (w : Polynomial ℤ[T;T⁻¹]) (c cp cn : ℤ[T;T⁻¹]),
    IsHalfKirbyColor (orderOf ((ζ : ℂ) ^ 2)) w ∧
    L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] k, if k ∈ S then w else Polynomial.X) c ∧
    positiveUnknot.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, w) cp ∧
    negativeUnknot.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, w) cn ∧
    v = eval₂ (Int.castRingHom ℂ) ζ c /
      (eval₂ (Int.castRingHom ℂ) ζ cp ^ sigPos (Λ.1.map (Int.cast : ℤ → ℚ)).toQuadraticForm' *
        eval₂ (Int.castRingHom ℂ) ζ cn ^ sigNeg (Λ.1.map (Int.cast : ℤ → ℚ)).toQuadraticForm')

end FramedLink

namespace Kauffman

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable (P : FramedLink (ℝ × ℝ × ℝ))
  (o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) {M : Type*}
  [TopologicalSpace M] (e : M ≃ₜ P.surgery) [ChartedSpace HM M] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [SecondCountableTopology M] [Fact (Module.finrank ℝ EM = 3)]
  (o : ManifoldOrientation IM M) (ζ : ℂˣ)

/-- The homeomorphism `e` from `M` to the surgery on `P` carries the orientation `o` of `M` to the
one that the surgery takes from space: every ball of `M` that `e` maps to a positively oriented ball
of space, outside the solid tori of `P`, is isotopic to a positively oriented ball chart of `M`. -/
def _root_.FramedLink.IsOrientedSurgery : Prop :=
  ∀ β ∈ isotopicBalls (ℝ × ℝ × ℝ) euclideanChart, ∀ β' : C(SkeinCube, M),
    (∀ x, ∃ h, e (β' x) = (Quot.mk P.SurgeryGlue (.inl ⟨β x, h⟩) : P.surgery)) →
      ∃ β₀ ∈ SkeinCube.orientedCharts o, β' ∈ isotopicBalls M β₀

/-- The linear map `f : S_ζ(M) → ℂ`, `M ≅ S³_P` as oriented manifolds
(`FramedLink.IsOrientedSurgery`), is an `RT0`: for every presentation `(L, S)` of a framed link
`L₀ ⊂ M` (`FramedLink.IsSurgeryImage`) and every linking matrix `Λ`, `f([L₀])` is a value of
`RT^ζ(M, L₀)` (`FramedLink.IsSO3ReshetikhinTuraevValueAt`). That such an `f` exists (the law
descends to `S_ζ(M)`) is the source's claim.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-map-rt0-s-m-c. -/
def IsSO3RTMap (f : skeinModule M o ℂ ζ →ₗ[ℂ] ℂ) : Prop :=
  P.IsOrientedSurgery e o ∧
    ∀ (L : FramedLink (ℝ × ℝ × ℝ)) (S : Set L.ι) (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ})
      (L₀ : FramedLink M), P.IsSurgeryImage e L S L₀ →
      L.IsSO3ReshetikhinTuraevValueAt S Λ ζ (f (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)))

/-- The linear map `g : S_ζ(M) → ℂ` is the twisted map `RTc` of the `RT0` `f`, for
`c ∈ H¹(M; ℤ/2) = Hom(π₁ M, ℤ/2)`: `f` is an `RT0` (`Kauffman.IsSO3RTMap`) and
`g([L₀]) = (-1)^{c(L₀)} f([L₀])` for every framed link `L₀ ⊂ M`, `c(L₀)` the sum of `c` on the
classes of the cores of `L₀` (conjugated to the basepoint along chosen paths).
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-maps-rtc-s-m-c-and-identification-of-central-characters. -/
def IsSO3RTTwistedMap [PathConnectedSpace M] (f : skeinModule M o ℂ ζ →ₗ[ℂ] ℂ)
    (c : Additive (PathConnectedSpace.FundamentalGroup M) →+ ZMod 2)
    (g : skeinModule M o ℂ ζ →ₗ[ℂ] ℂ) : Prop :=
  IsSO3RTMap P e o ζ f ∧ ∀ L₀ : FramedLink M,
    g (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) =
      (-1) ^ (∑ k, c (.ofMul (FundamentalGroup.Concat.mk (((PathConnectedSpace.somePath _ _).trans
        ((L₀.toFun k).comp ⟨fun θ => (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩).circleLoop).trans
        (PathConnectedSpace.somePath _ _).symm)))).val *
      f (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1))

end Kauffman

namespace Kauffman

/-- The half Kirby colour is the Kirby colour of `Kauffman.IsKirbyColor` at `r = (N - 1)/2 + 1`:
the same relation on the same range `i < (N - 1) / 2`.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_iff_isKirbyColor (N : ℕ) (w : Polynomial ℤ[T;T⁻¹]) :
    IsHalfKirbyColor N w ↔ IsKirbyColor ((N - 1) / 2 + 1) w := by
  rw [IsHalfKirbyColor, IsKirbyColor, Nat.add_sub_cancel]

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem exists_isHalfKirbyColor (h : BracketValueExists) (N : ℕ) : ∃ w, IsHalfKirbyColor N w := by
  obtain ⟨w, hw⟩ := exists_isKirbyColor h ((N - 1) / 2 + 1)
  exact ⟨w, (isHalfKirbyColor_iff_isKirbyColor N w).2 hw⟩

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isHalfKirbyColor_unique (h : BracketValueUnique) {N : ℕ} {w w' : Polynomial ℤ[T;T⁻¹]}
    (hw : IsHalfKirbyColor N w) (hw' : IsHalfKirbyColor N w') : w = w' :=
  isKirbyColor_unique h ((isHalfKirbyColor_iff_isKirbyColor N w).1 hw)
    ((isHalfKirbyColor_iff_isKirbyColor N w').1 hw')

end Kauffman

namespace FramedLink

open Kauffman

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem exists_isSO3ReshetikhinTuraevValueAt (h : BracketValueExists) (L : FramedLink (ℝ × ℝ × ℝ))
    (S : Set L.ι) (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) (ζ : ℂˣ) :
    ∃ v, L.IsSO3ReshetikhinTuraevValueAt S Λ ζ v := by
  classical
  obtain ⟨w, hw⟩ := exists_isHalfKirbyColor h (orderOf ((ζ : ℂ) ^ 2))
  obtain ⟨c, hc⟩ := exists_isMultiBracketValue h L
    (⨂ₜ[ℤ[T;T⁻¹]] k, if k ∈ S then w else Polynomial.X)
  obtain ⟨cp, hcp⟩ := exists_isMultiBracketValue h positiveUnknot (⨂ₜ[ℤ[T;T⁻¹]] _, w)
  obtain ⟨cn, hcn⟩ := exists_isMultiBracketValue h negativeUnknot (⨂ₜ[ℤ[T;T⁻¹]] _, w)
  exact ⟨_, w, c, cp, cn, hw, by convert hc, hcp, hcn, rfl⟩

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem isSO3ReshetikhinTuraevValueAt_unique (h : BracketValueUnique)
    {L : FramedLink (ℝ × ℝ × ℝ)} {S : Set L.ι} {Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}}
    {ζ : ℂˣ} {v v' : ℂ} (hv : L.IsSO3ReshetikhinTuraevValueAt S Λ ζ v)
    (hv' : L.IsSO3ReshetikhinTuraevValueAt S Λ ζ v') : v = v' := by
  obtain ⟨w, c, cp, cn, hw, hc, hcp, hcn, rfl⟩ := hv
  obtain ⟨w', c', cp', cn', hw', hc', hcp', hcn', rfl⟩ := hv'
  obtain rfl := isHalfKirbyColor_unique h hw hw'
  rw [isMultiBracketValue_unique h hc hc', isMultiBracketValue_unique h hcp hcp',
    isMultiBracketValue_unique h hcn hcn']

end FramedLink

namespace Kauffman

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
variable {P : FramedLink (ℝ × ℝ × ℝ)} {M : Type*}
  [TopologicalSpace M] {e : M ≃ₜ P.surgery} [ChartedSpace HM M] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [SecondCountableTopology M] [Fact (Module.finrank ℝ EM = 3)]
  {o : ManifoldOrientation IM M} {ζ : ℂˣ}

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-map-rt0-s-m-c. -/
theorem IsSO3RTMap.apply_eq (h : BracketValueUnique) {f g : skeinModule M o ℂ ζ →ₗ[ℂ] ℂ}
    (hf : IsSO3RTMap P e o ζ f) (hg : IsSO3RTMap P e o ζ g) {L : FramedLink (ℝ × ℝ × ℝ)}
    {S : Set L.ι} (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) {L₀ : FramedLink M}
    (hL : P.IsSurgeryImage e L S L₀) :
    f (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) =
      g (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) :=
  FramedLink.isSO3ReshetikhinTuraevValueAt_unique h (hf.2 L S Λ L₀ hL) (hg.2 L S Λ L₀ hL)

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-the-maps-rtc-s-m-c-and-identification-of-central-characters. -/
theorem IsSO3RTTwistedMap.apply_eq [PathConnectedSpace M] (h : BracketValueUnique)
    {c : Additive (PathConnectedSpace.FundamentalGroup M) →+ ZMod 2}
    {f f' g g' : skeinModule M o ℂ ζ →ₗ[ℂ] ℂ} (hg : IsSO3RTTwistedMap P e o ζ f c g)
    (hg' : IsSO3RTTwistedMap P e o ζ f' c g') {L : FramedLink (ℝ × ℝ × ℝ)}
    {S : Set L.ι} (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) {L₀ : FramedLink M}
    (hL : P.IsSurgeryImage e L S L₀) :
    g (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) =
      g' (Submodule.Quotient.mk (.single (Quot.mk _ L₀) 1)) := by
  rw [hg.2, hg'.2, hg.1.apply_eq h hg'.1 Λ hL]

end Kauffman

namespace Kauffman

variable (o₃ : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

/-- See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9.
Catalogue: qt-con-so-3-reshetikhin-turaev-invariant. -/
theorem halfKirbyColor_eq_of_isHalfKirbyColor (hA : BracketValueAgrees)
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o₃)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o₃ (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {N : ℕ} {w : Polynomial ℤ[T;T⁻¹]} (hw : IsHalfKirbyColor N w) : halfKirbyColor o₃ N = w := by
  obtain ⟨d, hd, rfl⟩ := hw
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [unknotBracket, multiBracket_eq_of_isMultiBracketValue hA o₃ ho h (hd i hi)]

end Kauffman
