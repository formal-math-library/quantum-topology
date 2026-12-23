/-
Flip intertwiners between the irreducible representations of a central character.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.FareySet.SignedAdjacency
import Canon.FareySet.SurfaceSymmetry
import Canon.QuantumTeichmuller.CuspElements
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.StateIntegral.FockGoncharovLine

/-!
# Quantum Teichmüller operators of mapping classes

For a non-degenerate ideal triangulation `T` the Heisenberg algebra has self-adjoint generators
`x e` for the edges with `[x e, x f] = 2 π i ħ σ e f`, `σ` the adjacency matrix.  An irreducible
representation with central character `lam` is given by the unitaries `W v = exp (i ∑ v e x e)`.
A flip acts by the product of the quantum dilogarithm of `x k` and a monomial intertwiner, and a
mapping class by a cluster transformation composed with a transport of the generators.

## Main definitions

* `FareySet.NondegenerateTriangulation`: the triangulations without self-folded triangles.
* `FareySet.IdealTriangulation.IsHeisenbergRepresentation`: the representations `V_{λ,T}`.
* `FareySet.IdealTriangulation.IsMonomialIntertwiner`: the operators `K'`.
* `FareySet.IdealTriangulation.flipIntertwiner`: the operators `K = Φ^ħ(x k) ∘ K'`.
* `FareySet.IdealTriangulation.IsFlipChainOperator`: the intertwiners `K^o_c` of words of flips
  and changes of indices.
* `FareySet.IdealTriangulation.IsMappingClassIntertwiner`: the operators `ρ_λ(φ)`.
-/

noncomputable section

namespace FareySet

/-- The *non-degenerate ideal triangulations* of a surface with edges indexed by `ι`: those
without self-folded triangle, among which the quantum Teichmüller representations are taken.

See more: standard textbooks -/
abbrev NondegenerateTriangulation {S : Type*} [TopologicalSpace S] (G : Type*) {C : Type*}
    [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] (p : E → S) (cusp : C → Filter E) (ι : Type*) :=
  {T : IdealTriangulation G p cusp ι // T.IsNondegenerate}

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

/-- The operators `W v`, `v` a real function on the edges, form an *irreducible representation
with central character* `lam` of the Heisenberg algebra of the triangulation `T`: they are a
strongly continuous family of isometries of a non-zero complex inner product space with
`W u W v = exp (-π i ħ σ(u,v)) W (u + v)`, `σ(u,v) = ∑ u e v f σ e f` for the adjacency matrix
`σ`, the central elements act by the character `lam`, and only `0` and the whole space are closed
invariant subspaces.  With `m c` the vector of the numbers of ends of the edges at the puncture or
marked point under a cusp `c`, a combination `∑ r c m c` in the kernel of `σ` acts by
`exp (i ∑ r c lam c)`.  At a puncture `m c` itself is in the kernel, so that
`W (t m c) = exp (i t lam c)`; of the marked points of a boundary component only the sum of their
vectors is.  With `hilbert` the space is a Hilbert space, and then `W v = exp (i ∑ v e x e)` for
self-adjoint operators `x e` with `[x e, x f] = 2 π i ħ σ e f`; the operators of flips and mapping
classes below are taken on Hilbert spaces alone.

See more: fock-goncharov-quantum-dilogarithm p.9
Convention: the Weyl form of the *-representation with central character, for G = SL₂ and the feed (σ, 1) of a triangulation; lam is a function on the cusps, meant to be constant on orbits, so of the punctures. Surfaces with marked points on the boundary, absent in the source, are allowed: lam is then a function of these points too, and the boundary arcs have generators. With `hilbert` H is complete, as in the source; by default any inner product space is allowed. -/
structure IsHeisenbergRepresentation (T : IdealTriangulation G p cusp ι) (ħ : ℝ) (lam : C → ℝ)
    (W : (ι → ℝ) → H →L[ℂ] H) (hilbert : Bool := false) : Prop where
  /-- The space is not zero. -/
  nontrivial : Nontrivial H
  /-- Every operator is an isometry. -/
  norm_map : ∀ v x, ‖W v x‖ = ‖x‖
  /-- The Weyl relations. -/
  map_mul : ∀ u v, W u * W v =
    Complex.exp ((-(Real.pi * ħ * ∑ e, ∑ f, u e * v f * T.adjacency e f) : ℝ) * Complex.I) •
      W (u + v)
  /-- Strong continuity. -/
  continuous : ∀ x, Continuous fun v => W v x
  /-- The central character. -/
  map_center : ∀ (s : Finset C) (r : C → ℝ),
    (∀ f, ∑ e, (∑ c ∈ s, r c * T.cuspEndCount c e) * T.adjacency e f = 0) →
      W (fun e => ∑ c ∈ s, r c * T.cuspEndCount c e) =
        Complex.exp ((∑ c ∈ s, r c * lam c : ℝ) * Complex.I) • 1
  /-- Irreducibility. -/
  irreducible : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ v, ∀ x ∈ K, W v x ∈ K) →
    K = ⊥ ∨ K = ⊤
  /-- With `hilbert` the space is a Hilbert space. -/
  complete : hilbert = true → CompleteSpace H := by simp

variable [DecidableEq ι]

/-- The group `t ↦ W (t δ_k)` of a generator is a unitary group. -/
theorem IsHeisenbergRepresentation.unitaryGroup {T : IdealTriangulation G p cusp ι} {ħ : ℝ}
    {lam : C → ℝ} {W : (ι → ℝ) → H →L[ℂ] H} (hW : T.IsHeisenbergRepresentation ħ lam W)
    (k : ι) : UnitaryGroup fun t : ℝ => W (t • Pi.single k 1) where
  map_zero := by
    ext x
    have h0 := DFunLike.congr_fun (hW.map_mul 0 0) x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_smul, add_zero, mul_apply_eq_comp] at h0
    have h1 : W 0 (W 0 x - x) = 0 := by rw [map_sub, h0, sub_self]
    have h2 := hW.norm_map 0 (W 0 x - x)
    rw [h1, norm_zero] at h2
    rw [zero_smul, one_apply_eq_self, ← sub_eq_zero, ← norm_eq_zero]
    exact h2.symm
  map_add s t := by
    rw [hW.map_mul, ← add_smul]
    have : ∀ e f : ι, (s • Pi.single k (1 : ℝ) : ι → ℝ) e * (t • Pi.single k (1 : ℝ) : ι → ℝ) f *
        (T.adjacency e f : ℝ) = 0 := fun e f => by
      by_cases he : e = k
      · by_cases hf : f = k
        · simp [he, hf, adjacency]
        · simp [hf]
      · simp [he]
    simp only [this, Finset.sum_const_zero, mul_zero, neg_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul]
  norm_map t := hW.norm_map _
  continuous x := (hW.continuous x).comp (continuous_id.smul continuous_const)

/-- The combination of generators to which the monomial part of the flip at `k` sends the
generator of the edge `i`: `-δ_k` for `i = k` and `δ_i + [σ i k]₊ δ_k` otherwise. -/
def monomialImage (T : IdealTriangulation G p cusp ι) (k i : ι) : ι → ℝ :=
  if i = k then -Pi.single k 1
  else Pi.single i 1 + ((max (T.adjacency i k) 0 : ℤ) : ℝ) • Pi.single k 1

/-- The unitary `K` from the space of `W'` to that of `W` is a *monomial intertwiner* of the flip
of `T` at `k`: it carries the generator `x' k` to `-x k` and `x' i`, `i ≠ k`, to
`x i + max (σ i k) 0 x k`.

See more: fock-goncharov-quantum-dilogarithm p.9 ; fock-goncharov-quantum-dilogarithm p.34
Convention: an identity K x' K⁻¹ = x of self-adjoint operators is read on the unitary groups they generate; the edges of the flipped triangulation have the indices of those of T. -/
def IsMonomialIntertwiner (T : IdealTriangulation G p cusp ι) (k : ι)
    (W : (ι → ℝ) → H →L[ℂ] H) (W' : (ι → ℝ) → H' →L[ℂ] H') (K : H' ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (i : ι) (t : ℝ) (x : H'), K (W' (t • Pi.single i 1) x) = W (t • T.monomialImage k i) (K x)

variable [CompleteSpace H]

/-- The *flip intertwiner* `K = K♯ ∘ K'` of the flip of `T` at the edge `k` into `T'`, from the
space of the representation `W'` of `T'` to that of the representation `W` of `T`: `K'` is the
monomial intertwiner of the flip and `K♯ = Φ^ħ(x k)` is the quantum dilogarithm of the generator
of the edge.

See more: fock-goncharov-quantum-dilogarithm p.9
Convention: K' is any unitary with the relations of the monomial part of the mutation; without self-folded triangle and for ħ > 0 there is exactly one up to a phase, so that K too is defined up to a phase. For ħ ≤ 0, outside the source's domain, Φ^ħ is 1. -/
def flipIntertwiner {T T' : IdealTriangulation G p cusp ι} {ħ : ℝ} {lam : C → ℝ}
    {W : (ι → ℝ) → H →L[ℂ] H} (hW : T.IsHeisenbergRepresentation ħ lam W) (k : ι)
    (_hk : T.IsFlip T' k) {W' : (ι → ℝ) → H' →L[ℂ] H'}
    (_hW' : T'.IsHeisenbergRepresentation ħ lam W') {K : H' ≃ₗᵢ[ℂ] H}
    (_hK : T.IsMonomialIntertwiner k W W' K) : H' →L[ℂ] H :=
  UnitaryGroup.functionalCalculus (U := fun t : ℝ => W (t • Pi.single k 1)) (hW.unitaryGroup k)
      (Complex.fockGoncharovPhiLine ħ) ∘L
    K.toLinearIsometry.toContinuousLinearMap

variable {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

/-- The operator `R` from the space of `T'` to that of `T` is an intertwiner `K^o_c` of the
cluster transformation `c` that leads from `T` to `T'` through non-degenerate triangulations and
is spelt by `w`: a letter `inl k` flips the edge `k` and acts by a flip intertwiner, a letter
`inr σ` indexes the edges anew, the edge `σ i` becoming `i`, and acts by the inverse of a unitary
`J` that takes the generator of `σ i` to that of `i`.  The first letter acts last.

See more: fock-goncharov-quantum-dilogarithm p.9
Convention: the words are read from T; of the feed isomorphisms a word takes the changes of indices of a triangulation, those induced by a mapping class entering IsMappingClassIntertwiner as J. ħ > 0 as in the source; for ħ ≤ 0, outside its domain, Φ^ħ is 1. -/
inductive IsFlipChainOperator (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) :
    List (ι ⊕ Equiv.Perm ι) → ∀ T T', (V T' →L[ℂ] V T) → Prop
  | refl (T : NondegenerateTriangulation G p cusp ι) :
      IsFlipChainOperator hW [] T T (ContinuousLinearMap.id ℂ (V T))
  | flip {w : List (ι ⊕ Equiv.Perm ι)} {T T' T'' : NondegenerateTriangulation G p cusp ι} (k : ι)
      (hk : T.1.IsFlip T'.1 k) (K : V T' ≃ₗᵢ[ℂ] V T)
      (hK : T.1.IsMonomialIntertwiner k (W T) (W T') K) {R : V T'' →L[ℂ] V T'}
      (hR : IsFlipChainOperator hW w T' T'' R) :
      IsFlipChainOperator hW (Sum.inl k :: w) T T'' (flipIntertwiner (hW T) k hk (hW T') hK ∘L R)
  | relabel {w : List (ι ⊕ Equiv.Perm ι)} {T T' T'' : NondegenerateTriangulation G p cusp ι}
      (σ : Equiv.Perm ι) (hσ : T'.1 = T.1.reindex σ) (J : V T ≃ₗᵢ[ℂ] V T')
      (hJ : ∀ (i : ι) (t : ℝ) (x : V T),
        J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x))
      {R : V T'' →L[ℂ] V T'} (hR : IsFlipChainOperator hW w T' T'' R) :
      IsFlipChainOperator hW (Sum.inr σ :: w) T T''
        (J.symm.toLinearIsometry.toContinuousLinearMap ∘L R)

/-- The operator `u` on the space of `T` is an operator `ρ_λ(φ)` of the homeomorphism `φ`: with a
lift `Φ` of `φ` to the Farey set, a cluster transformation from `T` to the triangulation `φ(T)`,
with some labelling `σ` of its edges, and a unitary `J` taking the generator of each edge of `T`
to that of its image, `u` is the composite of an intertwiner of the transformation and `J`.

See more: fock-goncharov-quantum-dilogarithm p.9
Convention: triangulations carry labels, so that φ(T) at the end of the transformation is the image of T re-indexed by some σ, whose edge i is the image of the edge σ i of T. -/
def IsMappingClassIntertwiner (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T))
    (T : NondegenerateTriangulation G p cusp ι) (φ : S ≃ₜ S)
    (u : V T →L[ℂ] V T) : Prop :=
  ∃ (T' : NondegenerateTriangulation G p cusp ι) (σ : Equiv.Perm ι)
    (Φ : orderNormalizer G C) (J : V T ≃ₗᵢ[ℂ] V T') (R : V T' →L[ℂ] V T)
    (w : List (ι ⊕ Equiv.Perm ι)),
    IsSymmetryOver p cusp φ Φ ∧ T'.1 = (T.1.map Φ).reindex σ ∧ IsFlipChainOperator hW w T T' R ∧
      (∀ (i : ι) (t : ℝ) (x : V T),
        J (W T (t • Pi.single (σ i) 1) x) = W T' (t • Pi.single i 1) (J x)) ∧
      u = R ∘L J.toLinearIsometry.toContinuousLinearMap

end IdealTriangulation

end FareySet
