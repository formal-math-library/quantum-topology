import Canon.Topology.Knot.ColoredJones.KauffmanBracket.BracketValue
import Canon.Topology.Knot.Khovanov.BlackboardCable

noncomputable section

open Set LaurentPolynomial unitInterval Real
open scoped Manifold TensorProduct

namespace FramedLink

/-- `c` is a value of the Kauffman multi-bracket `⟨x⟩_L` of the framed link `L ⊂ ℝ³` at
`x ∈ ⨂_{L.ι} ℤ[A^{±1}][z]`: writing `x = Σ_i x_i z^{i_1} ⊗ … ⊗ z^{i_n}` in the monomial basis
(`Basis.piTensorProduct` of `Polynomial.basisMonomials`, the basis through which the standing
`Kauffman.multiBracketSkein` is defined), there is a family `v` with `v i` a bracket value
(`FramedLink.IsBracketValue`) of the cable `L(z^{i_1}, …, z^{i_n}) = L.cable i` for every `i` in
the support of `x`, and `c = Σ_i x_i v_i`: the printed definition on monomials, extended
`ℤ[A^{±1}]`-linearly. `ℝ³` stands for
`S³`, as in the standing module.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
def IsMultiBracketValue (L : FramedLink (ℝ × ℝ × ℝ))
    (x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]) (c : ℤ[T;T⁻¹]) : Prop :=
  ∃ v : (L.ι → ℕ) → ℤ[T;T⁻¹],
    (∀ i ∈ ((Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
        x).support, (L.cable i).IsBracketValue (v i)) ∧
      c = ((Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
        x).sum fun i a => a * v i

end FramedLink

namespace Kauffman

/-- `c` is a value of `⟨P(z)⟩ = ⟨P(z)⟩_U`, the multi-bracket of the standing `0`-framed unknot
`U = FramedLink.unknot` at `P ∈ ℤ[A^{±1}][z]` (`FramedLink.IsMultiBracketValue`); the relation
beside the conditional `Kauffman.unknotBracket`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
def IsUnknotBracketValue (P : Polynomial ℤ[T;T⁻¹]) (c : ℤ[T;T⁻¹]) : Prop :=
  FramedLink.unknot.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, P) c

/-- Expected true: the copies of
`D'` (pushed along the normals of `D` by `0, ε, …, (m - 1) ε`) and the parallel sub-annuli of the
framing annulus of `K` are isotopic inside a blackboard band of `D`, through the pushes by
`δ ≤ ε`, all diagrams; the isotopy is ambient by isotopy extension. Not proved in this library;
used nowhere as a hypothesis of a definition.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
def BlackboardCableTie : Prop :=
  ∀ (K : FramedLink (ℝ × ℝ × ℝ)) (D D' : Khovanov.PlaneDiagram) (m : ℕ),
    K.IsBlackboardLinkOf D → D.IsBlackboardCable m D' → (K.cable fun _ => m).IsBlackboardLinkOf D'

end Kauffman

namespace FramedLink

variable {L : FramedLink (ℝ × ℝ × ℝ)}

/-- A value of the multi-bracket from any finite set `s` of multi-indices that contains the
support of `x`, with bracket values of the cables on all of `s`: `Σ_{i ∈ s} x_i v_i`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isMultiBracketValue_of_subset {x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]}
    (s : Finset (L.ι → ℕ))
    (hs : ((Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
      x).support ⊆ s)
    (v : (L.ι → ℕ) → ℤ[T;T⁻¹]) (hv : ∀ i ∈ s, (L.cable i).IsBracketValue (v i)) :
    L.IsMultiBracketValue x
      (∑ i ∈ s, (Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
        x i * v i) :=
  ⟨v, fun i hi => hv i (hs hi),
    (Finsupp.sum_of_support_subset _ hs (fun i a => a * v i) fun _ _ => zero_mul _).symm⟩

/-- The monomial `z^{i_1} ⊗ … ⊗ z^{i_n}` is the basis vector `i` of the monomial basis: its
coefficients are `1` at `i` and `0` elsewhere.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem repr_tprod_X_pow (i : L.ι → ℕ) :
    (Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr
      (⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ i k) = Finsupp.single i 1 := by
  have hx : (⨂ₜ[ℤ[T;T⁻¹]] k, (Polynomial.X ^ i k : Polynomial ℤ[T;T⁻¹])) =
      (Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]) i := by
    rw [Basis.piTensorProduct_apply]
    simp only [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  rw [hx, Module.Basis.repr_self]

/-- On the monomial `z^{i_1} ⊗ … ⊗ z^{i_n}` the multi-bracket values are exactly the bracket
values of the cable `L(z^{i_1}, …, z^{i_n})`: the printed
`⟨z^{i_1}, …, z^{i_n}⟩_L = ⟨L(z^{i_1}, …, z^{i_n})⟩`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isMultiBracketValue_tprod_X_pow_iff (i : L.ι → ℕ) (c : ℤ[T;T⁻¹]) :
    L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] k, Polynomial.X ^ i k) c ↔
      (L.cable i).IsBracketValue c := by
  rw [IsMultiBracketValue, repr_tprod_X_pow, Finsupp.support_single _ one_ne_zero]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Finsupp.sum_single_index (zero_mul _), one_mul]
    exact hv i (Finset.mem_singleton_self i)
  · intro hc
    refine ⟨fun _ => c, fun j hj => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hj]
      exact hc
    · rw [Finsupp.sum_single_index (zero_mul _), one_mul]

/-- LINEARITY in scalars, outright: if `c` is a value at `x`, then `a * c` is a value at `a • x`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem IsMultiBracketValue.smul {x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]}
    {c : ℤ[T;T⁻¹]} (h : L.IsMultiBracketValue x c) (a : ℤ[T;T⁻¹]) :
    L.IsMultiBracketValue (a • x) (a * c) := by
  obtain ⟨v, hv, rfl⟩ := h
  set B := Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]
  have hs : (B.repr (a • x)).support ⊆ (B.repr x).support := by
    rw [map_smul]
    exact Finsupp.support_smul
  have key := isMultiBracketValue_of_subset (x := a • x) _ hs v hv
  convert key using 1
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- LINEARITY in sums: if `c` is a value at `x` and `d` a value at `y`, and every cable whose
multi-index lies in both supports has at most one bracket value, then `c + d` is a value at
`x + y`. (Without that hypothesis two different bracket values of one cable could be used for
`x` and for `y`; the relation is linear where it is single-valued.)
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem IsMultiBracketValue.add {x y : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]}
    {c d : ℤ[T;T⁻¹]} (hx : L.IsMultiBracketValue x c) (hy : L.IsMultiBracketValue y d)
    (hu : ∀ i ∈ ((Basis.piTensorProduct fun _ : L.ι =>
        Polynomial.basisMonomials ℤ[T;T⁻¹]).repr x).support,
      i ∈ ((Basis.piTensorProduct fun _ : L.ι =>
        Polynomial.basisMonomials ℤ[T;T⁻¹]).repr y).support →
      ∀ a b, (L.cable i).IsBracketValue a → (L.cable i).IsBracketValue b → a = b) :
    L.IsMultiBracketValue (x + y) (c + d) := by
  classical
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  set B := Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]
  set s := (B.repr x).support ∪ (B.repr y).support
  let u : (L.ι → ℕ) → ℤ[T;T⁻¹] := fun i => if i ∈ (B.repr x).support then v i else w i
  have hu' : ∀ i ∈ s, (L.cable i).IsBracketValue (u i) := by
    intro i hi
    by_cases h : i ∈ (B.repr x).support
    · simp only [u, if_pos h]
      exact hv i h
    · simp only [u, if_neg h]
      exact hw i ((Finset.mem_union.1 hi).resolve_left h)
  have hs : (B.repr (x + y)).support ⊆ s := by
    rw [map_add]
    exact Finsupp.support_add
  have key := isMultiBracketValue_of_subset (x := x + y) s hs u hu'
  convert key using 1
  have ex : (B.repr x).sum (fun i a => a * v i) = ∑ i ∈ s, B.repr x i * u i := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => zero_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ (B.repr x).support
    · simp only [u, if_pos h]
    · rw [Finsupp.notMem_support_iff.1 h, zero_mul, zero_mul]
  have ey : (B.repr y).sum (fun i a => a * w i) = ∑ i ∈ s, B.repr y i * u i := by
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => zero_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hy' : i ∈ (B.repr y).support
    · by_cases h : i ∈ (B.repr x).support
      · simp only [u, if_pos h]
        rw [hu i h hy' _ _ (hv i h) (hw i hy')]
      · simp only [u, if_neg h]
    · rw [Finsupp.notMem_support_iff.1 hy', zero_mul, zero_mul]
  rw [ex, ey, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, Finsupp.add_apply, add_mul]

/-- LINEARITY in sums where the supports of `x` and `y` in the monomial basis are disjoint,
outright.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem IsMultiBracketValue.add_of_disjoint {x y : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]}
    {c d : ℤ[T;T⁻¹]} (hx : L.IsMultiBracketValue x c) (hy : L.IsMultiBracketValue y d)
    (hd : Disjoint
      ((Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr x).support
      ((Basis.piTensorProduct fun _ : L.ι => Polynomial.basisMonomials ℤ[T;T⁻¹]).repr y).support) :
    L.IsMultiBracketValue (x + y) (c + d) :=
  hx.add hy fun _ hix hiy => (Finset.disjoint_left.1 hd hix hiy).elim

end FramedLink

namespace Kauffman

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem exists_isMultiBracketValue (h : BracketValueExists) (L : FramedLink (ℝ × ℝ × ℝ))
    (x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]) : ∃ c, L.IsMultiBracketValue x c := by
  choose v hv using fun i : L.ι → ℕ => h (L.cable i)
  exact ⟨_, v, fun i _ => hv i, rfl⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isMultiBracketValue_unique (h : BracketValueUnique) {L : FramedLink (ℝ × ℝ × ℝ)}
    {x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]} {c c' : ℤ[T;T⁻¹]}
    (hc : L.IsMultiBracketValue x c) (hc' : L.IsMultiBracketValue x c') : c = c' := by
  obtain ⟨v, hv, rfl⟩ := hc
  obtain ⟨v', hv', rfl⟩ := hc'
  exact Finsupp.sum_congr fun i hi => by rw [h _ _ _ (hv i hi) (hv' i hi)]

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isMultiBracketValue_add (h : BracketValueUnique) {L : FramedLink (ℝ × ℝ × ℝ)}
    {x y : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]} {c d : ℤ[T;T⁻¹]}
    (hx : L.IsMultiBracketValue x c) (hy : L.IsMultiBracketValue y d) :
    L.IsMultiBracketValue (x + y) (c + d) :=
  hx.add hy fun i _ _ => h (L.cable i)

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem multiBracket_eq_of_isMultiBracketValue (hA : BracketValueAgrees)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {L : FramedLink (ℝ × ℝ × ℝ)} {x : ⨂[ℤ[T;T⁻¹]] _ : L.ι, Polynomial ℤ[T;T⁻¹]}
    {c : ℤ[T;T⁻¹]} (hc : L.IsMultiBracketValue x c) : multiBracket o L x = c := by
  obtain ⟨v, hv, rfl⟩ := hc
  rw [multiBracket, LinearMap.comp_apply, multiBracketSkein, Module.Basis.constr_apply,
    map_finsuppSum]
  refine Finsupp.sum_congr fun i hi => ?_
  rw [map_smul, hA o ho h _ _ (hv i hi), smul_eq_mul]

end Kauffman

namespace FramedLink

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isMultiBracketValue_of_isBlackboardCable (hT : Kauffman.BlackboardCableTie)
    {K : FramedLink (ℝ × ℝ × ℝ)} {D D' : Khovanov.PlaneDiagram} {m : ℕ}
    (hK : K.IsBlackboardLinkOf D) (hD : D.IsBlackboardCable m D') :
    K.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, Polynomial.X ^ m) D'.kauffmanBracket :=
  (isMultiBracketValue_tprod_X_pow_iff (fun _ => m) _).2 ⟨D', hT K D D' m hK hD, rfl⟩

end FramedLink
