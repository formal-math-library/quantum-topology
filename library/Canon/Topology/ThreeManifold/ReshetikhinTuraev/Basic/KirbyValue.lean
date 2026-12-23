import Canon.Topology.Knot.ColoredJones.KauffmanBracket.MultiBracketValue
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

noncomputable section

open Set LaurentPolynomial unitInterval Real
open scoped Manifold TensorProduct

namespace Kauffman

/-- `ω` is a Kirby colouring `ω_r = Σ_{i=0}^{r-2} ⟨e_i⟩ e_i` of `K_A(T) ≅ ℤ[A^{±1}][z]`
(`e_i = Polynomial.Chebyshev.S _ i`): there are bracket values `d i` of `⟨e_i⟩ = ⟨e_i⟩_U` at the
standing `0`-framed unknot (`Kauffman.IsUnknotBracketValue`), `i ≤ r - 2`, with
`ω = Σ_{i=0}^{r-2} d_i e_i`. Read at every `r`, as the
standing `Kauffman.kirbyColor` is (the sum is empty for `r ≤ 1`); the printed regime `r ≥ 3` is a
hypothesis of statements.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsKirbyColor (r : ℕ) (ω : Polynomial ℤ[T;T⁻¹]) : Prop :=
  ∃ d : ℕ → ℤ[T;T⁻¹], (∀ i ∈ Finset.range (r - 1),
      IsUnknotBracketValue (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)) (d i)) ∧
    ω = ∑ i ∈ Finset.range (r - 1),
      Polynomial.C (d i) * Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)

/-- `ω` is an SO(3) Kirby colouring `ω'_r = Σ_{i=0}^{m-1} ⟨e_{2i}⟩ e_{2i}` for odd `r = 2m + 1`:
there are bracket values `d i` of `⟨e_{2i}⟩_U` at the standing `0`-framed unknot, `i ≤ m - 1`, with
`ω = Σ_{i=0}^{m-1} d_i e_{2i}`, `m = (r - 1) / 2`. For even `r` the same formula is read, as in the
standing `Kauffman.so3KirbyColor` (outside the source). A relation, not a function.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsSO3KirbyColor (r : ℕ) (ω : Polynomial ℤ[T;T⁻¹]) : Prop :=
  ∃ d : ℕ → ℤ[T;T⁻¹], (∀ i ∈ Finset.range ((r - 1) / 2),
      IsUnknotBracketValue (Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)) (d i)) ∧
    ω = ∑ i ∈ Finset.range ((r - 1) / 2),
      Polynomial.C (d i) * Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ)

end Kauffman

namespace FramedLink

/-- `c` is a value of `⟨ω_r, …, ω_r⟩_L`, the multi-bracket of the framed link `L` with every
component coloured by a Kirby colouring: there is `ω` with `Kauffman.IsKirbyColor r ω` and `c` a
value of `L.IsMultiBracketValue (ω ⊗ … ⊗ ω)`. At `L = U_+` (`FramedLink.positiveUnknot`) this is
the printed `⟨ω_r⟩_{U_+}` of `κ_r = η_r ⟨ω_r⟩_{U_+}`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsKirbyBracketValue (L : FramedLink (ℝ × ℝ × ℝ)) (r : ℕ) (c : ℤ[T;T⁻¹]) : Prop :=
  ∃ ω, Kauffman.IsKirbyColor r ω ∧ L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, ω) c

/-- `c` is a value of `⟨ω'_r, …, ω'_r⟩_L` for an SO(3) Kirby colouring `ω'_r`
(`Kauffman.IsSO3KirbyColor`); at `L = U_+` the printed `⟨ω'_r⟩_{U_+}` of `κ'_r`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsSO3KirbyBracketValue (L : FramedLink (ℝ × ℝ × ℝ)) (r : ℕ) (c : ℤ[T;T⁻¹]) : Prop :=
  ∃ ω, Kauffman.IsSO3KirbyColor r ω ∧ L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, ω) c

end FramedLink

namespace Kauffman

/-- `κ` is a value of the normalisation `κ_r = η_r ⟨ω_r⟩_{U_+}` at `A ∈ ℂˣ`: `κ = η_r(A²) · c(A)`
for a value `c` of `⟨ω_r⟩_{U_+}` (`FramedLink.IsKirbyBracketValue` at the standing
`FramedLink.positiveUnknot`), `η_r` the standing `TuraevViro.eta` at `q = A²`, as in the standing
`Kauffman.kirbyNormalization`. `A` is free; the printed roots of unity are left to statements
that need them.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsKirbyNormalizationValue (r : ℕ) (A : ℂˣ) (κ : ℂ) : Prop :=
  ∃ c, FramedLink.positiveUnknot.IsKirbyBracketValue r c ∧
    κ = TuraevViro.eta r (A ^ 2) * eval₂ (Int.castRingHom ℂ) A c

/-- `κ` is a value of the SO(3) normalisation `κ'_r = η'_r ⟨ω'_r⟩_{U_+}` at `A ∈ ℂˣ`, `η'_r` the
standing `TuraevViro.so3Eta` at `q = A²`, as in the standing `Kauffman.so3KirbyNormalization`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def IsSO3KirbyNormalizationValue (r : ℕ) (A : ℂˣ) (κ : ℂ) : Prop :=
  ∃ c, FramedLink.positiveUnknot.IsSO3KirbyBracketValue r c ∧
    κ = TuraevViro.so3Eta r (A ^ 2) * eval₂ (Int.castRingHom ℂ) A c

/--
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6 (the factor `(-1)^i A^{i² + 2i}` of the coloured Jones polynomial;
that a `+1` kink contributes it, and not its inverse, is the library's reading).
Catalogue: qt-con-kirby-coloring. -/
def twistEigenvalue (i : ℕ) : ℤ[T;T⁻¹] := (-1) ^ i * T ((i : ℤ) ^ 2 + 2 * i)

/-- Expected: `e_i` on the
framing-`+1` unknot is `μ_i` times `e_i` on the `0`-framed one (a `+1` kink is `-A³`). Not proved in
this library: the library proves its conclusion at `i = 0` for every diagram and at `i ≤ 1` for the
built diagram `posKink`; beyond that it needs the cables of a kinked diagram
and their state sums; which sign of the
kink is `+1` in the library's diagram convention is not proved here. Used nowhere as
a hypothesis of a definition.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
def PositiveTwistOnDiagrams : Prop :=
  ∀ (D : Khovanov.PlaneDiagram) (E : ℕ → Khovanov.PlaneDiagram),
    FramedLink.positiveUnknot.IsBlackboardLinkOf D → (∀ n, D.IsBlackboardCable n (E n)) →
    ∀ i : ℕ, (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).sum (fun n a => a * (E n).kauffmanBracket) =
      twistEigenvalue i * (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ)).eval (-T 2 - T (-2))

end Kauffman

namespace FramedLink

/-- On a framed link with ONE component, a polynomial colour `P = Σ_n p_n zⁿ` has the multi-bracket
value `Σ_n p_n v_n` as soon as `v_n` is a bracket value of the cable `L(zⁿ)` for every `n` in the
support of `P`.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isMultiBracketValue_tprod_of_unique {L : FramedLink (ℝ × ℝ × ℝ)} [Unique L.ι]
    (P : Polynomial ℤ[T;T⁻¹]) (v : ℕ → ℤ[T;T⁻¹])
    (hv : ∀ n ∈ P.support, (L.cable fun _ => n).IsBracketValue (v n)) :
    L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, P) (P.sum fun n a => a * v n) := by
  classical
  have hr : ∀ i : L.ι → ℕ,
      (Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
        (⨂ₜ[ℤ[T;T⁻¹]] _, P) i = P.coeff (i default) := by
    intro i
    rw [Basis.piTensorProduct_repr_tprod_apply, Fintype.prod_unique]
    rfl
  have hi : ∀ i : L.ι → ℕ, (fun _ => i default) = i := fun i =>
    funext fun k => by rw [Subsingleton.elim k default]
  refine ⟨fun i => v (i default), fun i his => ?_, ?_⟩
  · have h0 : P.coeff (i default) ≠ 0 := by rwa [Finsupp.mem_support_iff, hr] at his
    have := hv (i default) (Polynomial.mem_support_iff.2 h0)
    rwa [hi i] at this
  · rw [Polynomial.sum_def, Finsupp.sum]
    refine Finset.sum_nbij' (fun n _ => n) (fun i => i default) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finsupp.mem_support_iff, hr]
      exact Polynomial.mem_support_iff.1 hn
    · intro i his
      rw [Finsupp.mem_support_iff, hr] at his
      exact Polynomial.mem_support_iff.2 his
    · intro n _
      rfl
    · intro i _
      exact hi i
    · intro n _
      rw [hr]

end FramedLink

namespace Kauffman

/-- The map `P ↦ Σ_n p_n v_n` is `ℤ[A^{±1}]`-linear in `P`: the value on `Σ_i C(d_i) P_i` is
`Σ_i d_i (Σ_n (P_i)_n v_n)`.

See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem sum_C_mul_sum_mul {ι : Type*} (s : Finset ι) (d : ι → ℤ[T;T⁻¹])
    (P : ι → Polynomial ℤ[T;T⁻¹]) (v : ℕ → ℤ[T;T⁻¹]) :
    (∑ i ∈ s, Polynomial.C (d i) * P i).sum (fun n a => a * v n) =
      ∑ i ∈ s, d i * (P i).sum (fun n a => a * v n) := by
  have key : ∀ Q : Polynomial ℤ[T;T⁻¹], Q.sum (fun n a => a * v n) =
      Polynomial.lsum (R := ℤ[T;T⁻¹]) (fun n => LinearMap.mulRight ℤ[T;T⁻¹] (v n)) Q := by
    intro Q
    rw [Polynomial.lsum_apply]
    rfl
  rw [key, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, key]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isKirbyColor (h : BracketValueExists) (r : ℕ) : ∃ ω, IsKirbyColor r ω := by
  choose d hd using fun i : ℕ => exists_isMultiBracketValue h FramedLink.unknot
    (⨂ₜ[ℤ[T;T⁻¹]] _, Polynomial.Chebyshev.S ℤ[T;T⁻¹] (i : ℤ))
  exact ⟨_, d, fun i _ => hd i, rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isSO3KirbyColor (h : BracketValueExists) (r : ℕ) : ∃ ω, IsSO3KirbyColor r ω := by
  choose d hd using fun i : ℕ => exists_isMultiBracketValue h FramedLink.unknot
    (⨂ₜ[ℤ[T;T⁻¹]] _, Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((2 * i : ℕ) : ℤ))
  exact ⟨_, d, fun i _ => hd i, rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isKirbyColor_unique (h : BracketValueUnique) {r : ℕ} {ω ω' : Polynomial ℤ[T;T⁻¹]}
    (hω : IsKirbyColor r ω) (hω' : IsKirbyColor r ω') : ω = ω' := by
  obtain ⟨d, hd, rfl⟩ := hω
  obtain ⟨d', hd', rfl⟩ := hω'
  exact Finset.sum_congr rfl fun i hi => by rw [isMultiBracketValue_unique h (hd i hi) (hd' i hi)]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isSO3KirbyColor_unique (h : BracketValueUnique) {r : ℕ} {ω ω' : Polynomial ℤ[T;T⁻¹]}
    (hω : IsSO3KirbyColor r ω) (hω' : IsSO3KirbyColor r ω') : ω = ω' := by
  obtain ⟨d, hd, rfl⟩ := hω
  obtain ⟨d', hd', rfl⟩ := hω'
  exact Finset.sum_congr rfl fun i hi => by rw [isMultiBracketValue_unique h (hd i hi) (hd' i hi)]

end Kauffman

namespace FramedLink

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isKirbyBracketValue (h : Kauffman.BracketValueExists) (L : FramedLink (ℝ × ℝ × ℝ))
    (r : ℕ) : ∃ c, L.IsKirbyBracketValue r c := by
  obtain ⟨ω, hω⟩ := Kauffman.exists_isKirbyColor h r
  obtain ⟨c, hc⟩ := Kauffman.exists_isMultiBracketValue h L (⨂ₜ[ℤ[T;T⁻¹]] _, ω)
  exact ⟨c, ω, hω, hc⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isSO3KirbyBracketValue (h : Kauffman.BracketValueExists)
    (L : FramedLink (ℝ × ℝ × ℝ)) (r : ℕ) : ∃ c, L.IsSO3KirbyBracketValue r c := by
  obtain ⟨ω, hω⟩ := Kauffman.exists_isSO3KirbyColor h r
  obtain ⟨c, hc⟩ := Kauffman.exists_isMultiBracketValue h L (⨂ₜ[ℤ[T;T⁻¹]] _, ω)
  exact ⟨c, ω, hω, hc⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isKirbyBracketValue_unique (h : Kauffman.BracketValueUnique)
    {L : FramedLink (ℝ × ℝ × ℝ)} {r : ℕ} {c c' : ℤ[T;T⁻¹]} (hc : L.IsKirbyBracketValue r c)
    (hc' : L.IsKirbyBracketValue r c') : c = c' := by
  obtain ⟨ω, hω, hc⟩ := hc
  obtain ⟨ω', hω', hc'⟩ := hc'
  obtain rfl := Kauffman.isKirbyColor_unique h hω hω'
  exact Kauffman.isMultiBracketValue_unique h hc hc'

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isSO3KirbyBracketValue_unique (h : Kauffman.BracketValueUnique)
    {L : FramedLink (ℝ × ℝ × ℝ)} {r : ℕ} {c c' : ℤ[T;T⁻¹]} (hc : L.IsSO3KirbyBracketValue r c)
    (hc' : L.IsSO3KirbyBracketValue r c') : c = c' := by
  obtain ⟨ω, hω, hc⟩ := hc
  obtain ⟨ω', hω', hc'⟩ := hc'
  obtain rfl := Kauffman.isSO3KirbyColor_unique h hω hω'
  exact Kauffman.isMultiBracketValue_unique h hc hc'

end FramedLink

namespace Kauffman

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isKirbyNormalizationValue (h : BracketValueExists) (r : ℕ) (A : ℂˣ) :
    ∃ κ, IsKirbyNormalizationValue r A κ := by
  obtain ⟨c, hc⟩ := FramedLink.exists_isKirbyBracketValue h FramedLink.positiveUnknot r
  exact ⟨_, c, hc, rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem exists_isSO3KirbyNormalizationValue (h : BracketValueExists) (r : ℕ) (A : ℂˣ) :
    ∃ κ, IsSO3KirbyNormalizationValue r A κ := by
  obtain ⟨c, hc⟩ := FramedLink.exists_isSO3KirbyBracketValue h FramedLink.positiveUnknot r
  exact ⟨_, c, hc, rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isKirbyNormalizationValue_unique (h : BracketValueUnique) {r : ℕ} {A : ℂˣ} {κ κ' : ℂ}
    (hκ : IsKirbyNormalizationValue r A κ) (hκ' : IsKirbyNormalizationValue r A κ') :
    κ = κ' := by
  obtain ⟨c, hc, rfl⟩ := hκ
  obtain ⟨c', hc', rfl⟩ := hκ'
  rw [FramedLink.isKirbyBracketValue_unique h hc hc']

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem isSO3KirbyNormalizationValue_unique (h : BracketValueUnique) {r : ℕ} {A : ℂˣ}
    {κ κ' : ℂ} (hκ : IsSO3KirbyNormalizationValue r A κ)
    (hκ' : IsSO3KirbyNormalizationValue r A κ') : κ = κ' := by
  obtain ⟨c, hc, rfl⟩ := hκ
  obtain ⟨c', hc', rfl⟩ := hκ'
  rw [FramedLink.isSO3KirbyBracketValue_unique h hc hc']

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kirbyColor_eq_of_isKirbyColor (hA : BracketValueAgrees)
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {r : ℕ} {ω : Polynomial ℤ[T;T⁻¹]} (hω : IsKirbyColor r ω) : kirbyColor o r = ω := by
  obtain ⟨d, hd, rfl⟩ := hω
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [unknotBracket, multiBracket_eq_of_isMultiBracketValue hA o ho h (hd i hi)]

/-- THE BRIDGE for the SO(3) colouring, under the same hypotheses.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem so3KirbyColor_eq_of_isSO3KirbyColor (hA : BracketValueAgrees)
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {r : ℕ} {ω : Polynomial ℤ[T;T⁻¹]} (hω : IsSO3KirbyColor r ω) : so3KirbyColor o r = ω := by
  obtain ⟨d, hd, rfl⟩ := hω
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [unknotBracket, multiBracket_eq_of_isMultiBracketValue hA o ho h (hd i hi)]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem kirbyNormalization_eq_of_isKirbyNormalizationValue (hA : BracketValueAgrees)
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {r : ℕ} {A : ℂˣ} {κ : ℂ} (hκ : IsKirbyNormalizationValue r A κ) :
    kirbyNormalization o r A = κ := by
  obtain ⟨c, ⟨ω, hω, hc⟩, rfl⟩ := hκ
  rw [kirbyNormalization, kirbyColor_eq_of_isKirbyColor o hA ho h hω,
    multiBracket_eq_of_isMultiBracketValue hA o ho h hc]

/-- THE BRIDGE for the SO(3) normalisation, under the same hypotheses.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem so3KirbyNormalization_eq_of_isSO3KirbyNormalizationValue (hA : BracketValueAgrees)
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {r : ℕ} {A : ℂˣ} {κ : ℂ} (hκ : IsSO3KirbyNormalizationValue r A κ) :
    so3KirbyNormalization o r A = κ := by
  obtain ⟨c, ⟨ω, hω, hc⟩, rfl⟩ := hκ
  rw [so3KirbyNormalization, so3KirbyColor_eq_of_isSO3KirbyColor o hA ho h hω,
    multiBracket_eq_of_isMultiBracketValue hA o ho h hc]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: qt-con-kirby-coloring. -/
theorem positiveUnknot_isMultiBracketValue_of_twist (hT : BlackboardCableTie)
    (hE : PositiveTwistOnDiagrams) {D : Khovanov.PlaneDiagram} {E : ℕ → Khovanov.PlaneDiagram}
    (hD : FramedLink.positiveUnknot.IsBlackboardLinkOf D)
    (hDE : ∀ n, D.IsBlackboardCable n (E n)) (s : Finset ℕ) (d : ℕ → ℤ[T;T⁻¹]) (g : ℕ → ℕ) :
    FramedLink.positiveUnknot.IsMultiBracketValue
      (⨂ₜ[ℤ[T;T⁻¹]] _, ∑ i ∈ s, Polynomial.C (d i) * Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g i : ℤ))
      (∑ i ∈ s, d i * (twistEigenvalue (g i) *
        (Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g i : ℤ)).eval (-T 2 - T (-2)))) := by
  have : Unique FramedLink.positiveUnknot.ι := inferInstanceAs (Unique Unit)
  have key := FramedLink.isMultiBracketValue_tprod_of_unique
    (L := FramedLink.positiveUnknot)
    (∑ i ∈ s, Polynomial.C (d i) * Polynomial.Chebyshev.S ℤ[T;T⁻¹] (g i : ℤ))
    (fun n => (E n).kauffmanBracket)
    (fun n _ => ⟨E n, hT _ D (E n) n hD (hDE n), rfl⟩)
  rw [sum_C_mul_sum_mul] at key
  convert key using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hE D E hD hDE (g i)]

end Kauffman
