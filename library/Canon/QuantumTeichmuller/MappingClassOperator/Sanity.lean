/-
Tests for the operators of flips and mapping classes.
-/
import Canon.QuantumTeichmuller.ChekhovFock
import Canon.QuantumTeichmuller.MappingClassOperator
import Canon.Lemmas.Analysis.UnitaryGroup.GeneratorGraph
import Canon.Lemmas.Analysis.UnitaryGroup.InvariantCore
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.FlipRelations
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.IncompleteSystem
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MappingClassProduct
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.PhaseCalculus
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.SphereAdjacency
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.QuantumTeichmuller.Projective.Existence
import Canon.Lemmas.QuantumTeichmuller.Projective.Representation
import Canon.Lemmas.QuantumTeichmuller.Projective.TorusFlip
import Canon.Lemmas.QuantumTeichmuller.Projective.TorusSymmetry
import Canon.Lemmas.QuantumTeichmuller.PtolemyRelations
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.FareySet.SymmetryIsotopy

/-!
# Tests for the quantum Teichmüller operators of mapping classes

* Points: every oriented punctured surface has one, and a folded triangulation is none.
* The representations: on the torus with one puncture they exist for every character, with
  `W (s δ₁) W (t δ₀) = exp (-4 π i ħ s t) W (t δ₀) W (s δ₁)`, for instance `x₁ = y` and
  `x₂ = 4 π i ħ d/dy` on `L²(ℝ)`; on the sphere with three punctures they are the characters
  `exp (i a · v)` on `ℂ`; the zero space and two copies of a character are not representations.
  With `hilbert` they are those on Hilbert spaces; on a subspace of `L²(ℝ)` that is not closed the
  torus has one that lacks completeness alone.
* A triangulation without self-folded triangle has representations with every central character,
  which fixes how the whole centre acts; on a single ideal triangle the sum of the generators acts
  by half the sum of the values at the vertices, and for `ħ ≠ 0` no vertex acts by numbers.
* The representations on Hilbert spaces: the operators are unitary, their generators are
  self-adjoint with the relation of Heisenberg on a common invariant core, only scalars commute
  with them, and two representations are equivalent exactly when their central characters agree.
  The exponentials of the generators give an action of the quantum torus by symmetric operators,
  and in all representations together no element but zero acts by zero.
* Monomial intertwiners: the values of the images of the generators on the torus, and on the
  sphere the signs decide.
* Flip intertwiners: they exist without self-folded triangles, are unitary and unique up to a phase;
  the value `Φ^ħ (a k)` on a character, and the generator of the flipped edge goes to its inverse.
* Cluster transformations: they compose, their words say where they end and their operators
  depend on the ends alone, up to a phase, whence the relations of the square and of the pentagon;
  on the sphere only changes of indices are left, on the torus a flip and every change of indices
  is one.
* Monomial intertwiners on `L²(ℝ)`: a reflection and a Gaussian, and the flip intertwiner
  `f ↦ Φ^ħ(y) exp (i y² / 4πħ) f(-y)`.
* Mapping classes: the product of operators of `φ` and `ψ` is one of `φ ψ`; on the torus the
  operators of the identity are exactly phases, and those of the translation `z ↦ z + 1` take the
  generator of each edge to that of its image, which has the index one less.
-/

noncomputable section

namespace FareySet.MappingClassOperatorTests

open IdealTriangulation FareySet.Modular QuantumTeichmuller Complex MeasureTheory
open scoped InnerProductSpace

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] {ħ : ℝ} {lam : C → ℝ}

/-- Property: the operators of two vectors commute up to `exp (-2 π i ħ σ(u, v))`. -/
theorem representation_commute {T : IdealTriangulation G p cusp ι}
    {W : (ι → ℝ) → H →L[ℂ] H} (hW : T.IsHeisenbergRepresentation ħ lam W) (u v : ι → ℝ) :
    W u * W v =
      Complex.exp ((-(2 * Real.pi * ħ * ∑ e, ∑ f, u e * v f * T.adjacency e f) : ℝ) * Complex.I) •
        (W v * W u) := by
  have hswap : ∑ e, ∑ f, v e * u f * (T.adjacency e f : ℝ) =
      -∑ e, ∑ f, u e * v f * (T.adjacency e f : ℝ) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [adjacency]
    push_cast
    ring
  rw [hW.map_mul, hW.map_mul, smul_smul, ← Complex.exp_add, add_comm v u, hswap]
  congr 2
  push_cast
  ring

/-- Property: the representations with `hilbert` are those on Hilbert spaces. -/
theorem isHeisenbergRepresentation_hilbert_iff {T : IdealTriangulation G p cusp ι}
    {W : (ι → ℝ) → H →L[ℂ] H} :
    T.IsHeisenbergRepresentation ħ lam W (hilbert := true) ↔
      CompleteSpace H ∧ T.IsHeisenbergRepresentation ħ lam W :=
  ⟨fun h => ⟨h.complete rfl, { h with complete := by simp }⟩,
    fun h => { h.2 with complete := fun _ => h.1 }⟩

omit [Fintype ι] in
/-- Property: a triangulation without self-folded triangle is a point of the subtype, and only
such a triangulation is. -/
theorem exists_eq_iff_isNondegenerate (T : IdealTriangulation G p cusp ι) :
    (∃ U : NondegenerateTriangulation G p cusp ι, U.1 = T) ↔ ∀ i, T.cornerCount i i = 0 :=
  ⟨fun ⟨U, hU⟩ => hU ▸ isNondegenerate_iff.1 U.2, fun h => ⟨⟨T, isNondegenerate_iff.2 h⟩, rfl⟩⟩

variable [DecidableEq ι] [CompleteSpace H]

/-- Property: a flip intertwiner is unitary. -/
theorem flipIntertwiner_unitary {T T' : IdealTriangulation G p cusp ι} {W : (ι → ℝ) → H →L[ℂ] H}
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hħ : 0 < ħ) (k : ι) (hk : T.IsFlip T' k)
    {W' : (ι → ℝ) → H' →L[ℂ] H'} (hW' : T'.IsHeisenbergRepresentation ħ lam W')
    {K : H' ≃ₗᵢ[ℂ] H} (hK : T.IsMonomialIntertwiner k W W' K) :
    ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ x, flipIntertwiner hW k hk hW' hK x = U x :=
  exists_linearIsometryEquiv_flipIntertwiner hW hħ hk hW' hK

/-- Property: every flip between triangulations without self-folded triangle has a monomial
intertwiner and so a flip intertwiner, and both are unique up to one phase. -/
theorem exists_flipIntertwiner [CompleteSpace H'] {T T' : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate) {W : (ι → ℝ) → H →L[ℂ] H}
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hħ : 0 < ħ) (k : ι) (hk : T.IsFlip T' k)
    {W' : (ι → ℝ) → H' →L[ℂ] H'} (hW' : T'.IsHeisenbergRepresentation ħ lam W') :
    ∃ (K : H' ≃ₗᵢ[ℂ] H) (hK : T.IsMonomialIntertwiner k W W' K),
      ∀ (K₂ : H' ≃ₗᵢ[ℂ] H) (hK₂ : T.IsMonomialIntertwiner k W W' K₂), ∃ z : Circle,
        (∀ x, K₂ x = (z : ℂ) • K x) ∧
          flipIntertwiner hW k hk hW' hK₂ = (z : ℂ) • flipIntertwiner hW k hk hW' hK := by
  obtain ⟨K, hK, huniq⟩ := exists_isMonomialIntertwiner hħ.ne' hT hT' hk hW hW'
  refine ⟨K, hK, fun K₂ hK₂ => ?_⟩
  obtain ⟨z, hz⟩ := huniq K₂ hK₂
  refine ⟨z, hz, ContinuousLinearMap.ext fun x => ?_⟩
  show (hW.unitaryGroup k).functionalCalculus (fockGoncharovPhiLine ħ) (K₂ x) = _
  rw [hz, map_smul]
  rfl

/-- Degenerate case: for `ħ ≤ 0`, outside the domain of the dilogarithm, the flip intertwiner is
the monomial one. -/
theorem flipIntertwiner_of_nonpos (hħ : ħ ≤ 0) {T T' : IdealTriangulation G p cusp ι} {k : ι}
    {W : (ι → ℝ) → H →L[ℂ] H} {W' : (ι → ℝ) → H' →L[ℂ] H'}
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hk : T.IsFlip T' k)
    (hW' : T'.IsHeisenbergRepresentation ħ lam W') {K : H' ≃ₗᵢ[ℂ] H}
    (hK : T.IsMonomialIntertwiner k W W' K) (x : H') :
    flipIntertwiner hW k hk hW' hK x = K x := by
  have h : fockGoncharovPhiLine ħ = 1 := by
    ext z
    simp [fockGoncharovPhiLine, faddeevPhiLine, Real.sqrt_eq_zero_of_nonpos hħ]
  rw [flipIntertwiner, h, map_one]
  rfl

/-- Property: a flip intertwiner carries the generator of the flipped edge to the negative of
that of the edge. -/
theorem flipIntertwiner_flipped {T T' : IdealTriangulation G p cusp ι} {k : ι}
    {W : (ι → ℝ) → H →L[ℂ] H} {W' : (ι → ℝ) → H' →L[ℂ] H'}
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hk : T.IsFlip T' k)
    (hW' : T'.IsHeisenbergRepresentation ħ lam W') {K : H' ≃ₗᵢ[ℂ] H}
    (hK : T.IsMonomialIntertwiner k W W' K) (t : ℝ) (x : H') :
    flipIntertwiner hW k hk hW' hK (W' (t • Pi.single k 1) x) =
      W ((-t) • Pi.single k 1) (flipIntertwiner hW k hk hW' hK x) := by
  have hc : Commute ((hW.unitaryGroup k).functionalCalculus (fockGoncharovPhiLine ħ))
      (W ((-t) • Pi.single k 1)) := by
    have h : (hW.unitaryGroup k).functionalCalculus (TrigPoly.char (-t)) =
        W ((-t) • Pi.single k 1) := by
      rw [UnitaryGroup.functionalCalculus_eq_calculus]
      exact (hW.unitaryGroup k).calculus_char (-t)
    rw [← h]
    exact (Commute.all (fockGoncharovPhiLine ħ) (TrigPoly.char (-t))).map
      (hW.unitaryGroup k).functionalCalculus
  show (hW.unitaryGroup k).functionalCalculus (fockGoncharovPhiLine ħ)
      (K (W' (t • Pi.single k 1) x)) = _
  rw [hK k t x, show T.monomialImage k k = -Pi.single k 1 from if_pos rfl, smul_neg, ← neg_smul]
  exact DFunLike.congr_fun hc.eq (K x)

variable {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

omit [CompleteSpace H] in
/-- Property: transformations compose, the one that starts first acting last. -/
theorem isFlipChainOperator_comp (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) {w w' : List (ι ⊕ Equiv.Perm ι)}
    {T T' T'' : NondegenerateTriangulation G p cusp ι} {R : V T' →L[ℂ] V T}
    {R' : V T'' →L[ℂ] V T'} (h : IsFlipChainOperator hW w T T' R)
    (h' : IsFlipChainOperator hW w' T' T'' R') :
    IsFlipChainOperator hW (w ++ w') T T'' (R ∘L R') :=
  h.comp h'

omit [CompleteSpace H] in
/-- Property: the operator of a transformation is unitary. -/
theorem isFlipChainOperator_unitary (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) (hħ : 0 < ħ) {w : List (ι ⊕ Equiv.Perm ι)}
    {T T' : NondegenerateTriangulation G p cusp ι} {R : V T' →L[ℂ] V T}
    (h : IsFlipChainOperator hW w T T' R) : ∃ U : V T' ≃ₗᵢ[ℂ] V T, ∀ x, R x = U x :=
  h.exists_linearIsometryEquiv hħ

omit [CompleteSpace H] in
/-- Property: the word of a transformation determines where it ends. -/
theorem isFlipChainOperator_end [IsFareyAction G C]
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) {w : List (ι ⊕ Equiv.Perm ι)}
    {T T₁ T₂ : NondegenerateTriangulation G p cusp ι} {R₁ : V T₁ →L[ℂ] V T}
    {R₂ : V T₂ →L[ℂ] V T} (h₁ : IsFlipChainOperator hW w T T₁ R₁)
    (h₂ : IsFlipChainOperator hW w T T₂ R₂) : T₁ = T₂ := by
  induction h₁ generalizing T₂ with
  | refl T =>
    cases h₂
    rfl
  | flip k hk K hK _ ih =>
    cases h₂ with
    | flip _ hk' K' hK' hR' =>
      obtain rfl := Subtype.ext (hk.unique hk')
      exact ih hR'
  | relabel σ hσ J hJ _ ih =>
    cases h₂ with
    | relabel _ hσ' J' hJ' hR' =>
      obtain rfl := Subtype.ext (hσ.trans hσ'.symm)
      exact ih hR'

omit [CompleteSpace H] in
/-- Property: the product of operators of `φ` and `ψ` is an operator of `φ ψ`. -/
theorem isMappingClassIntertwiner_mul (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation ħ lam (W T)) (hħ : ħ ≠ 0)
    {T : NondegenerateTriangulation G p cusp ι} {φ ψ : S ≃ₜ S} {u v : V T →L[ℂ] V T}
    (hu : IsMappingClassIntertwiner hW T φ u) (hv : IsMappingClassIntertwiner hW T ψ v) :
    IsMappingClassIntertwiner hW T (φ * ψ) (u * v) :=
  hu.mul hħ hv

end General

section Hilbert

open FurtherTheory.WeylOrbit

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ħ : ℝ} {lam : C → ℝ}
  {T : IdealTriangulation G p cusp ι} {W : (ι → ℝ) → H →L[ℂ] H}

/-- The Weyl relations with the matrix `π ħ σ`. -/
theorem representation_weyl (hW : T.IsHeisenbergRepresentation ħ lam W) (u v : ι → ℝ) :
    W u * W v = cexp ((-∑ e, ∑ f, u e * v f * (Real.pi * ħ * T.adjacency e f) : ℝ) * I) •
      W (u + v) := by
  rw [hW.map_mul]
  simp only [Finset.mul_sum]
  congr 5
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The form of the matrix `π ħ σ` is alternating. -/
theorem adjacency_alt (T : IdealTriangulation G p cusp ι) (ħ : ℝ) (u : ι → ℝ) :
    ∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) = 0 := by
  have h : ∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) =
      -∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [adjacency]
    push_cast
    ring
  linarith

/-- The operator of the vector zero is the identity. -/
theorem representation_zero (hW : T.IsHeisenbergRepresentation ħ lam W) : W 0 = 1 :=
  hW.map_zero

open Classical in
/-- Property: a combination of the vectors of the numbers of ends is central exactly when at every
boundary arc the coefficients of the two ends agree, so at a puncture without condition. -/
theorem center_iff (s : Finset C) (r : C → ℝ) :
    (∀ f, ∑ e, (∑ c ∈ s, r c * T.cuspEndCount c e) * T.adjacency e f = 0) ↔
      ∀ a b : C, a ≠ b → (∀ c, ¬ sbtw a c b) →
        ∑ c ∈ s with a ∈ MulAction.orbit G c, r c = ∑ c ∈ s with b ∈ MulAction.orbit G c, r c :=
  sum_cuspEndCount_mul_adjacency_eq_zero_iff s r

/-- Property: the central character of a representation is a function of the punctures. -/
theorem representation_character (hW : T.IsHeisenbergRepresentation ħ lam W) (g : G) (c : C) :
    lam (g • c) = lam c :=
  hW.map_smul g c

/-- Property: the multiples of a vector act by operators that commute with the representation
exactly when the adjacency matrix kills the vector. -/
theorem representation_commute_iff (hħ : ħ ≠ 0) (hW : T.IsHeisenbergRepresentation ħ lam W)
    (v : ι → ℝ) :
    (∀ (t : ℝ) u, Commute (W (t • v)) (W u)) ↔ ∀ f, ∑ e, v e * T.adjacency e f = 0 := by
  classical
  have hsum : ∀ u : ι → ℝ, ∑ e, ∑ f, v e * u f * (T.adjacency e f : ℝ) =
      ∑ f, u f * ∑ e, v e * T.adjacency e f := fun u => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hmul : ∀ (t : ℝ) (u : ι → ℝ), ∑ e, ∑ f, (t • v) e * u f * (T.adjacency e f : ℝ) =
      t * ∑ f, u f * ∑ e, v e * T.adjacency e f := fun t u => by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · intro h f
    have := hW.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hne : ∀ t : ℝ, (W (Pi.single f 1) * W (t • v)) x ≠ 0 := fun t => by
      rw [← norm_ne_zero_iff, mul_apply_eq_comp, hW.norm_map, hW.norm_map]
      exact norm_ne_zero_iff.2 hx
    have h1 : ∀ t : ℝ, cexp ((t * (-(2 * Real.pi * ħ * ∑ e, v e * T.adjacency e f)) : ℝ) * I) =
        1 := fun t => by
      have h2 := representation_commute hW (t • v) (Pi.single f 1)
      rw [(h t _).eq, hmul] at h2
      have h3 := DFunLike.congr_fun h2 x
      rw [smul_apply] at h3
      have h4 := smul_left_injective ℂ (hne t) ((one_smul ℂ _).trans h3)
      rw [show (∑ g, (Pi.single f 1 : ι → ℝ) g * ∑ e, v e * (T.adjacency e g : ℝ)) =
        ∑ e, v e * T.adjacency e f by simp [Pi.single_apply]] at h4
      rw [← h4.symm]
      congr 3
      ring
    have h5 := Complex.eq_zero_of_forall_exp h1
    simpa [hħ, Real.pi_ne_zero] using h5
  · intro h t u
    have h2 := representation_commute hW (t • v) u
    rw [hmul] at h2
    simp only [h, mul_zero, Finset.sum_const_zero, neg_zero, ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul] at h2
    exact h2

/-- Property: the central character fixes how the whole centre acts.  A vector that the adjacency
matrix kills is a combination of the vectors of the numbers of ends, and it acts by the same
combination of the values of the character. -/
theorem representation_center (hT : T.IsNondegenerate) (hW : T.IsHeisenbergRepresentation ħ lam W)
    {v : ι → ℝ} (hv : ∀ f, ∑ e, v e * T.adjacency e f = 0) :
    ∃ (s : Finset C) (r : C → ℝ), (v = fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∧
      W v = cexp ((∑ c ∈ s, r c * lam c : ℝ) * I) • 1 := by
  classical
  obtain ⟨s, r, rfl, h⟩ := exists_eq_sum_cuspEndCount hT (v := v)
    (mem_formRadical.2 fun f => by simpa [hT.signedAdjacency_apply] using hv f)
  exact ⟨s, r, rfl, hW.map_center s r h⟩

variable [CompleteSpace H]

/-- Property: on a Hilbert space every operator is unitary, and its adjoint is that of the opposite
vector. -/
theorem representation_unitary (hW : T.IsHeisenbergRepresentation ħ lam W) (v : ι → ℝ) :
    W v ∈ unitary (H →L[ℂ] H) ∧ star (W v) = W (-v) := by
  have h0 := representation_zero hW
  have hs : star (W v) = W (-v) := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact (inner_apply_left (representation_weyl hW) (adjacency_alt T ħ) h0 hW.norm_map v x y).symm
  have h1 := mul_neg_eq_one (representation_weyl hW) (adjacency_alt T ħ) h0
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, hs⟩
  · rw [hs]
    simpa using h1 (-v)
  · rw [hs, h1]

/-- Property: on a Hilbert space the representation is one of the Heisenberg algebra by
self-adjoint operators.  On a dense subspace that all `W v` preserve there are operators `x e` with
self-adjoint closure and `[x e, x f] = 2 π i ħ σ e f`, the group of `v` is generated by
`∑ v e x e`, and where all edges are inner the central element of each puncture acts by `lam`. -/
theorem representation_heisenbergAlgebra (hW : T.IsHeisenbergRepresentation ħ lam W) :
    ∃ (D : Submodule ℂ H) (x : ι → Module.End ℂ D), Dense (D : Set H) ∧
      (∀ v, ∀ f ∈ D, W v f ∈ D) ∧
      (∀ (v : ι → ℝ) (f : D), HasDerivAt (fun t : ℝ => W (t • v) (f : H))
        (I • ((∑ e, (v e : ℂ) • x e) f : H)) 0) ∧
      (∀ e f, x e * x f - x f * x e = (2 * Real.pi * I * ħ * T.adjacency e f : ℂ) • 1) ∧
      (∀ e, IsSelfAdjoint (LinearPMap.mk D (D.subtype ∘ₗ x e)).closure) ∧
      ((∀ i, T.IsInnerEdge i) →
        ∀ c, ∑ e, (T.cuspEndCount c e : ℂ) • x e = (lam c : ℂ) • 1) := by
  classical
  have := T.isFareyAction
  have h0 := representation_zero hW
  have hw := representation_weyl hW
  have hder : ∀ (v : ι → ℝ) (f : entireVectors W), HasDerivAt (fun t : ℝ => W (t • v) (f : H))
      (I • ((∑ e, (v e : ℂ) • complexGenerator hw (Pi.single e 1)) f : H)) 0 := fun v f => by
    rw [← complexGenerator_eq_sum hw fun e => (v e : ℂ)]
    exact hasDerivAt_complexGenerator hw v f
  have hinv : ∀ v, ∀ f ∈ entireVectors W, W v f ∈ entireVectors W := fun v f hf => by
    have h := isEntireOrbit_apply hw ⟨f, hf⟩ fun i => v i
    rw [(isEntireOrbit_extendedOrbit W ⟨f, hf⟩).apply_real] at h
    exact ⟨_, h⟩
  have hdense := dense_entireVectors hw (adjacency_alt T ħ) h0 hW.norm_map hW.continuous
  refine ⟨entireVectors W, fun e => complexGenerator hw (Pi.single e 1), hdense, hinv, hder,
    fun e f => ?_, fun e => ?_, fun hin c => ?_⟩
  · rw [complexGenerator_commutator hw h0]
    congr 1
    simp only [complexForm, Pi.single_apply, adjacency]
    simp
    ring
  · have hs : (fun i => ((Pi.single e 1 : ι → ℝ) i : ℂ)) = Pi.single e 1 := by
      ext i
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have h1 := hasDerivAt_complexGenerator hw (Pi.single e 1)
    rw [hs] at h1
    rw [((hW.unitaryGroup e).closure_eq_generator_of_invariant h1 hdense subset_rfl
      fun t => hinv _).2]
    exact (hW.unitaryGroup e).isSelfAdjoint_generator'
  · refine LinearMap.ext fun f => Subtype.ext ?_
    have h := hder (fun e => (T.cuspEndCount c e : ℝ)) f
    have h1 : HasDerivAt (fun t : ℝ => cexp ((t * lam c : ℝ) * I) • (f : H))
        ((lam c * I) • (f : H)) 0 := by
      have h2 := (((((hasDerivAt_id (0 : ℝ)).mul_const (lam c)).ofReal_comp).mul_const
        I).cexp).smul_const (f : H)
      simpa using h2
    have h3 : (fun t : ℝ => W (t • fun e => (T.cuspEndCount c e : ℝ)) (f : H)) =
        fun t : ℝ => cexp ((t * lam c : ℝ) * I) • (f : H) := by
      funext t
      rw [hW.map_endCount hin]
      rfl
    rw [h3] at h
    have h4 := h.unique h1
    rw [mul_comm (lam c : ℂ), mul_smul] at h4
    simpa using smul_right_injective H I_ne_zero h4

/-- Property: on a Hilbert space only the scalars commute with all operators of the
representation. -/
theorem representation_commutant [DecidableEq ι] (hT : T.IsNondegenerate)
    (hW : T.IsHeisenbergRepresentation ħ lam W) {A : H →L[ℂ] H} (hA : ∀ v, Commute A (W v)) :
    ∃ z : ℂ, A = z • 1 :=
  WeylSystem.exists_eq_smul_one_of_commute (hW.weylSystem hT) hW.irreducible hA

/-- Property: the representations on Hilbert spaces are parametrised by the central characters:
two of them are unitarily equivalent exactly when their characters agree at the central elements. -/
theorem representation_equiv_iff_center [DecidableEq ι] (hħ : ħ ≠ 0) (hT : T.IsNondegenerate)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {lam' : C → ℝ} {W' : (ι → ℝ) → H' →L[ℂ] H'} (hW : T.IsHeisenbergRepresentation ħ lam W)
    (hW' : T.IsHeisenbergRepresentation ħ lam' W') :
    (∃ U : H ≃ₗᵢ[ℂ] H', ∀ v x, U (W v x) = W' v (U x)) ↔
      ∀ (s : Finset C) (r : C → ℝ),
        (∀ f, ∑ e, (∑ c ∈ s, r c * T.cuspEndCount c e) * T.adjacency e f = 0) →
          ∑ c ∈ s, r c * lam c = ∑ c ∈ s, r c * lam' c := by
  have := T.isFareyAction
  constructor
  · rintro ⟨U, hU⟩ s r hr
    refine sub_eq_zero.1 (Complex.eq_zero_of_forall_exp fun t => ?_)
    have := hW.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hr' : ∀ f, ∑ e, (∑ c ∈ s, t * r c * T.cuspEndCount c e) * T.adjacency e f = 0 :=
      fun f => by
        rw [← mul_zero t, ← hr f, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by simp only [mul_assoc, ← Finset.mul_sum]
    have h := hU (fun e => ∑ c ∈ s, t * r c * T.cuspEndCount c e) x
    rw [hW.map_center s (fun c => t * r c) hr', hW'.map_center s (fun c => t * r c) hr'] at h
    simp only [smul_apply, one_apply_eq_self, map_smul, mul_assoc, ← Finset.mul_sum] at h
    have h1 := smul_left_injective ℂ (U.map_ne_zero_iff.2 hx) h
    rw [mul_sub, ofReal_sub, sub_mul, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  · intro h
    obtain ⟨θ, hθ⟩ := hW.exists_character
    obtain ⟨θ', hθ'⟩ := hW'.exists_character
    obtain ⟨K, hK⟩ := (hW'.isCharacterSystem hT hθ').exists_intertwines hħ
      (hW.isCharacterSystem hT hθ) (L := LinearMap.id) Function.surjective_id
      (fun _ _ => rfl) fun v hv => by
        obtain ⟨r, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (formRadical_le_span hT hv)
        have e := h r.support r fun f => by
          simpa [Finsupp.sum, hT.signedAdjacency_apply] using mem_formRadical.1 hv f
        simpa [Finsupp.sum, hθ, hθ'] using e.symm
    exact ⟨K, hK⟩

/-- Property: where all edges are inner, two representations on Hilbert spaces are unitarily
equivalent exactly when their characters agree at every puncture. -/
theorem representation_equiv_iff [DecidableEq ι] (hħ : ħ ≠ 0) (hT : T.IsNondegenerate)
    (hin : ∀ i, T.IsInnerEdge i)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {lam' : C → ℝ} {W' : (ι → ℝ) → H' →L[ℂ] H'} (hW : T.IsHeisenbergRepresentation ħ lam W)
    (hW' : T.IsHeisenbergRepresentation ħ lam' W') :
    (∃ U : H ≃ₗᵢ[ℂ] H', ∀ v x, U (W v x) = W' v (U x)) ↔ lam = lam' := by
  rw [representation_equiv_iff_center hħ hT hW hW']
  refine ⟨fun h => funext fun c => ?_, fun h s r _ => by rw [h]⟩
  simpa using h {c} 1 (by simpa using sum_cuspEndCount_mul_adjacency (K := ℝ) hin c)

omit [CompleteSpace H] in
/-- Property: on a surface without boundary the central character is read at the punctures: the
vectors of the numbers of ends there act by it, and no more is asked. -/
theorem representation_iff_endCount (hin : ∀ i, T.IsInnerEdge i) :
    T.IsHeisenbergRepresentation ħ lam W ↔ Nontrivial H ∧ (∀ v x, ‖W v x‖ = ‖x‖) ∧
      (∀ u v, W u * W v =
        cexp ((-(Real.pi * ħ * ∑ e, ∑ f, u e * v f * T.adjacency e f) : ℝ) * I) • W (u + v)) ∧
      (∀ x, Continuous fun v => W v x) ∧
      (∀ (c : C) (t : ℝ),
        W (t • fun e => (T.cuspEndCount c e : ℝ)) = cexp ((t * lam c : ℝ) * I) • 1) ∧
      ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ v, ∀ x ∈ K, W v x ∈ K) → K = ⊥ ∨ K = ⊤ := by
  classical
  refine ⟨fun h => ⟨h.nontrivial, h.norm_map, h.map_mul, h.continuous, h.map_endCount hin,
    h.irreducible⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, fun s r h => ?_, h6, by simp⟩⟩
  clear h
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -⟩ := T.exists_three
    simpa [← Pi.zero_def] using h5 c 0
  | insert a s ha ih =>
    have h0 : ∑ e, ∑ f, (r a • fun e => (T.cuspEndCount a e : ℝ)) e *
        (∑ c ∈ s, r c * T.cuspEndCount c f) * (T.adjacency e f : ℝ) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      rw [← mul_zero (r a * ∑ c ∈ s, r c * T.cuspEndCount c f),
        ← sum_cuspEndCount_mul_adjacency (K := ℝ) hin a f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h := h3 (r a • fun e => (T.cuspEndCount a e : ℝ))
      fun e => ∑ c ∈ s, r c * T.cuspEndCount c e
    rw [h0, h5, ih, smul_mul_smul_comm, one_mul, ← Complex.exp_add, mul_zero, neg_zero, ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul] at h
    simp only [Finset.sum_insert ha, ofReal_add, add_mul]
    exact h.symm

omit [CompleteSpace H] in
/-- Example: every triangulation without self-folded triangle has representations on Hilbert spaces
with every central character, also on a surface with marked points on the boundary. -/
theorem exists_representation [DecidableEq ι] (hħ : ħ ≠ 0) (hT : T.IsNondegenerate)
    (hlam : ∀ (g : G) (c : C), lam (g • c) = lam c) :
    ∃ (m : ℕ) (W : (ι → ℝ) → Schrodinger.L2 (Fin m) →L[ℂ] Schrodinger.L2 (Fin m)),
      T.IsHeisenbergRepresentation ħ lam W (hilbert := true) := by
  obtain ⟨θ, hθ⟩ := T.exists_functional hlam
  obtain ⟨m, -, W, hW⟩ := exists_dim_isCharacterSystem T.signedAdjacency_apply_eq_neg θ hħ
  exact ⟨m, W, isHeisenbergRepresentation_hilbert_iff.2
    ⟨inferInstance, hW.isHeisenbergRepresentation hT hθ⟩⟩

/-- The action of the quantum torus of the triangulation on the entire vectors of a representation
on a Hilbert space: the monomial of the exponents `k` acts by `exp (∑ k e x e)`, the value at
`-i k` of the entire function that extends the orbit. -/
def quantumTorusAction (hW : T.IsHeisenbergRepresentation ħ lam W) :
    T.ChekhovFock ℂ (Units.mk0 (cexp (Real.pi * I * ħ)) (exp_ne_zero _)) →ₐ[ℂ]
      Module.End ℂ (entireVectors W) :=
  Skein.QuantumTorus.lift
    (fun k => complexOperator (representation_weyl hW) fun e => -I * ((k e : ℝ) : ℂ))
    (fun k l => by
      have h1 : (fun e => -I * ((k e : ℝ) : ℂ)) + (fun e => -I * ((l e : ℝ) : ℂ)) =
          fun e => -I * (((k + l) e : ℝ) : ℂ) := by
        funext e
        simp only [Pi.add_apply]
        push_cast
        ring
      rw [complexOperator_mul, h1]
      congr 1
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]
      congr 1
      simp only [complexForm, edgeForm, AddMonoidHom.mk'_apply]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      linear_combination (-(k e : ℂ) * l f * Real.pi * ħ * T.adjacency e f * I) * I_sq)
    (by
      rw [← complexOperator_zero (representation_weyl hW) (representation_zero hW)]
      congr 1
      ext e
      simp)

/-- Property: the quantum torus acts by symmetric operators through the exponentials of the
generators, and where all edges are inner the central monomial of a puncture acts by `exp lam`. -/
theorem representation_quantumTorus (hW : T.IsHeisenbergRepresentation ħ lam W) :
    Dense (entireVectors W : Set H) ∧
      (∀ (k : ι → ℤ) (f : entireVectors W), ∃ F : ℂ → H, Differentiable ℂ F ∧
        (∀ t : ℝ, F t = W (t • fun e => (k e : ℝ)) f) ∧
          F (-I) = quantumTorusAction hW (Skein.QuantumTorus.e _ _ k) f) ∧
      (∀ (k : ι → ℤ) (f g : entireVectors W),
        ⟪(quantumTorusAction hW (Skein.QuantumTorus.e _ _ k) f : H), g⟫_ℂ =
          ⟪(f : H), quantumTorusAction hW (Skein.QuantumTorus.e _ _ k) g⟫_ℂ) ∧
      ((∀ i, T.IsInnerEdge i) → ∀ c,
        quantumTorusAction hW (Skein.QuantumTorus.e _ _ fun e => (T.cuspEndCount c e : ℤ)) =
          cexp (lam c) • 1) := by
  have := T.isFareyAction
  have h0 := representation_zero hW
  have hw := representation_weyl hW
  have hΘ : ∀ k : ι → ℤ, quantumTorusAction hW (Skein.QuantumTorus.e _ _ k) =
      complexOperator hw fun e => -I * ((k e : ℝ) : ℂ) := fun k =>
    Skein.QuantumTorus.lift_e _ _ _ k
  have hX : ∀ (k : ι → ℤ) (f : entireVectors W), ∃ F : ℂ → H, Differentiable ℂ F ∧
      (∀ t : ℝ, F t = W (t • fun e => (k e : ℝ)) f) ∧
        F (-I) = quantumTorusAction hW (Skein.QuantumTorus.e _ _ k) f := by
    intro k f
    have hf := isEntireOrbit_extendedOrbit W f
    refine ⟨fun z => extendedOrbit W f fun e => z * ((k e : ℝ) : ℂ),
      (hf.contDiff.differentiable (by simp)).comp (by fun_prop), fun t => ?_, by rw [hΘ]; rfl⟩
    have h1 := hf.apply_real (t • fun e => (k e : ℝ))
    simpa using h1
  refine ⟨dense_entireVectors hw (adjacency_alt T ħ) h0 hW.norm_map hW.continuous, hX,
    fun k f g => ?_, fun hin c => ?_⟩
  · rw [hΘ]
    exact inner_complexOperator hw (adjacency_alt T ħ) h0 hW.norm_map _ f g
  · rw [hΘ, ← complexOperator_eq_smul_one hw (hW.map_endCount hin c)]
    simp

/-- Property: the quantum torus embeds in the operators: an element that is not zero acts by an
operator that is not zero, in all representations of some central character. -/
theorem quantumTorusAction_embedding.{u} [DecidableEq ι] (hħ : ħ ≠ 0) (hT : T.IsNondegenerate)
    {x : T.ChekhovFock ℂ (Units.mk0 (cexp (Real.pi * I * ħ)) (exp_ne_zero _))} (hx : x ≠ 0) :
    ∃ lam : C → ℝ, (∀ (g : G) (c : C), lam (g • c) = lam c) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (W : (ι → ℝ) → H →L[ℂ] H) (hW : T.IsHeisenbergRepresentation ħ lam W),
        quantumTorusAction hW x ≠ 0 := by
  classical
  have := T.isFareyAction
  have := T.finite_quotient_orbitRel
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel G C))
  by_contra! hcon
  refine hx ((Skein.QuantumTorus.basis _ T.edgeForm).repr.map_eq_zero_iff.1 ?_)
  set a := (Skein.QuantumTorus.basis _ T.edgeForm).repr x with ha
  refine Finsupp.ext fun k₀ => ?_
  by_contra! hk₀
  rw [Finsupp.zero_apply] at hk₀
  -- the difference of two exponents and its coordinates in the radical
  let r : (ι → ℤ) → ι → ℝ := fun k e => (k e : ℝ) - k₀ e
  have hs : ∀ k, ∃ s : Quotient (MulAction.orbitRel G C) → ℝ, r k ∈ formRadical T.signedAdjacency →
      ∑ j, s j • (fun e => (T.cuspEndCount j.out e : ℝ)) = r k := fun k => by
    by_cases hr : r k ∈ formRadical T.signedAdjacency
    · have h := formRadical_le_span hT hr
      have hrange : (Set.range fun (d : C) e => (T.cuspEndCount d e : ℝ)) =
          Set.range fun (j : Quotient (MulAction.orbitRel G C)) e =>
            (T.cuspEndCount j.out e : ℝ) := by
        refine Set.Subset.antisymm ?_ (Set.range_subset_iff.2 fun j => ⟨j.out, rfl⟩)
        rintro _ ⟨d, rfl⟩
        obtain ⟨j, ⟨g, rfl⟩, -⟩ := existsUnique_mem_orbit_out (G := G) d
        exact ⟨j, by simp [T.cuspEndCount_smul]⟩
      rw [hrange, Submodule.mem_span_range_iff_exists_fun] at h
      obtain ⟨s, hs⟩ := h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose s hs using hs
  -- the values of the form at an exponent
  let φ : (ι → ℤ) → (ι → ℝ) →ₗ[ℝ] ℝ := fun k =>
    (1 / 2 : ℝ) • xForm ħ T.signedAdjacency (fun _ => 1) fun e => k e
  have hφ : ∀ k v, φ k v = ∑ e, ∑ f, (k e : ℝ) * v f * (Real.pi * ħ * T.adjacency e f) := by
    intro k v
    simp only [φ, LinearMap.smul_apply, xForm_one_apply, ← hT.sum_adjacency, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hrad : ∀ k, φ k = φ k₀ → r k ∈ formRadical T.signedAdjacency := fun k hk => by
    refine (forall_xForm_eq_zero_iff hħ).1 fun v => ?_
    have h := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) hk
    have h1 : r k = (fun e => (k e : ℝ)) - fun e => (k₀ e : ℝ) := rfl
    rw [h1, map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun h v
  have key : ∀ μ : Quotient (MulAction.orbitRel G C) → ℝ,
      ∑ k ∈ a.support with φ k = φ k₀, cexp (∑ j, s k j * μ j : ℝ) • a k = 0 := fun μ => by
    obtain ⟨H, _, _, _, W, hW, h0⟩ := hcon (fun c => μ (Quotient.mk _ c)) fun g c =>
      congrArg μ (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))
    have := hW.nontrivial
    have hw := representation_weyl hW
    obtain ⟨θ, hθ⟩ := hW.exists_character
    have hsys := hW.isCharacterSystem hT hθ
    have hsum : ∑ k ∈ a.support, a k •
        complexOperator hw (fun e => -I * ((k e : ℝ) : ℂ)) = 0 := by
      rw [← h0, ← (Skein.QuantumTorus.basis _ T.edgeForm).linearCombination_repr x,
        Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Skein.QuantumTorus.basis_apply, quantumTorusAction, Skein.QuantumTorus.lift_e]
    have h1 := sum_filter_complexOperator_eq_zero hw (adjacency_alt T ħ)
      (representation_zero hW) hφ hsum (Finsupp.mem_support_iff.2 hk₀)
    have h2 : ∀ k, φ k = φ k₀ →
        complexOperator hw (fun e => -I * ((k e : ℝ) : ℂ)) *
          complexOperator hw (fun e => -I * ((-k₀ e : ℝ) : ℂ)) =
        cexp (∑ j, s k j * μ j : ℝ) • 1 := fun k hk => by
      have hθr : θ (r k) = ∑ j, s k j * μ j := by
        rw [← hs k (hrad k hk), map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hθ, smul_eq_mul, Quotient.out_eq]
      have h3 : complexForm (fun e f => Real.pi * ħ * T.adjacency e f)
          (fun e => -I * ((k e : ℝ) : ℂ)) (fun e => -I * ((-k₀ e : ℝ) : ℂ)) = 0 := by
        have h4 := (hφ k fun e => k₀ e).symm.trans
          ((LinearMap.congr_fun hk _).trans ((hφ k₀ _).trans (adjacency_alt T ħ fun e => k₀ e)))
        rw [← ofReal_zero, ← h4, complexForm]
        push_cast
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
        linear_combination (-(k e : ℂ) * k₀ f * Real.pi * ħ * T.adjacency e f) * I_sq
      rw [complexOperator_mul, h3, ← hθr,
        ← complexOperator_eq_smul_one hw (r := r k) fun t => by
          rw [hsys.character _ (Submodule.smul_mem _ t (hrad k hk)), map_smul, smul_eq_mul]]
      rw [neg_zero, zero_mul, Complex.exp_zero, one_smul]
      congr 1
      ext e
      simp only [Pi.add_apply, r]
      push_cast
      ring
    have hD : Nontrivial (entireVectors W) := by
      rw [Submodule.nontrivial_iff_ne_bot]
      intro hbot
      have hd := (representation_quantumTorus hW).1
      obtain ⟨y, hy⟩ := exists_ne (0 : H)
      rw [hbot] at hd
      exact hy (by simpa using hd y)
    have h5 := congrArg (· * complexOperator hw
      (fun e => -I * ((-k₀ e : ℝ) : ℂ))) h1
    simp only [Finset.sum_mul, smul_mul_assoc, zero_mul] at h5
    rw [Finset.sum_congr rfl fun k hk => by rw [h2 k (Finset.mem_filter.1 hk).2, smul_smul],
      ← Finset.sum_smul] at h5
    rw [← (smul_eq_zero.1 h5).resolve_right one_ne_zero]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the exponentials of the central characters are independent
  let ψ : (ι → ℤ) → (Quotient (MulAction.orbitRel G C) → ℝ) →ₗ[ℝ] ℝ := fun k =>
    ∑ j, s k j • LinearMap.proj j
  have hψ : ∀ k μ, ψ k μ = ∑ j, s k j * μ j := fun k μ => by simp [ψ]
  have hmem : k₀ ∈ a.support.filter fun k => φ k = φ k₀ :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hk₀, rfl⟩
  have hlin := sum_filter_eq_zero ψ
    (a.support.filter fun k => φ k = φ k₀) a (fun μ => by simpa only [hψ] using key μ) hmem
  have hmem' : k₀ ∈ (a.support.filter fun k => φ k = φ k₀).filter fun k => ψ k = ψ k₀ :=
    Finset.mem_filter.2 ⟨hmem, rfl⟩
  rw [Finset.sum_eq_single_of_mem k₀ hmem' fun k hk hne => absurd (funext fun e => ?_) hne] at hlin
  · exact hk₀ hlin
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  have h1 := congrFun (hs k (hrad k (Finset.mem_filter.1 hk1).2)) e
  have h2 := congrFun (hs k₀ (hrad k₀ rfl)) e
  have h3 := LinearMap.congr_fun hk2 fun j => (T.cuspEndCount j.out e : ℝ)
  rw [hψ, hψ] at h3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r, sub_self] at h1 h2
  rw [h1, h2, sub_eq_zero] at h3
  exact_mod_cast h3

end Hilbert

section Relations

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

/-- Property: where every edge has faces on both sides, any two triangulations are joined by a
transformation, and its operator does not depend on the transformation, up to a phase. -/
theorem isFlipChainOperator_relations (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T T' : NondegenerateTriangulation G p cusp ι) :
    ∃ R : V T' →L[ℂ] V T, (∃ w, IsFlipChainOperator hW w T T' R) ∧
      ∀ w' R', IsFlipChainOperator hW w' T T' R' → ∃ z : Circle, R' = (z : ℂ) • R := by
  obtain ⟨w, R, hR⟩ := exists_isFlipChainOperator hħ hW hin T T'
  exact ⟨R, ⟨w, hR⟩, fun w' R' hR' => hR.exists_eq_smul hħ hin hR'⟩

/-- Property: the relation of the square (or rectangle).  Two flips at edges with no corner between
them can be made in either order, and their intertwiners commute up to a phase. -/
theorem flipIntertwiner_square (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    {T T₁ T₂ : NondegenerateTriangulation G p cusp ι} {k l : ι} (hkl : k ≠ l)
    (h₁ : T.1.IsFlip T₁.1 k) (h₂ : T.1.IsFlip T₂.1 l)
    (h : T.1.cornerCount k l = 0) (h' : T.1.cornerCount l k = 0) :
    ∃ (T₃ : NondegenerateTriangulation G p cusp ι) (h₁₃ : T₁.1.IsFlip T₃.1 l)
      (h₂₃ : T₂.1.IsFlip T₃.1 k),
      ∀ (K₁ : V T₁ ≃ₗᵢ[ℂ] V T) (K₂ : V T₂ ≃ₗᵢ[ℂ] V T) (K₁₃ : V T₃ ≃ₗᵢ[ℂ] V T₁)
        (K₂₃ : V T₃ ≃ₗᵢ[ℂ] V T₂) (hK₁ : T.1.IsMonomialIntertwiner k (W T) (W T₁) K₁)
        (hK₂ : T.1.IsMonomialIntertwiner l (W T) (W T₂) K₂)
        (hK₁₃ : T₁.1.IsMonomialIntertwiner l (W T₁) (W T₃) K₁₃)
        (hK₂₃ : T₂.1.IsMonomialIntertwiner k (W T₂) (W T₃) K₂₃), ∃ z : Circle,
        flipIntertwiner (hW T) l h₂ (hW T₂) hK₂ ∘L flipIntertwiner (hW T₂) k h₂₃ (hW T₃) hK₂₃ =
          (z : ℂ) • (flipIntertwiner (hW T) k h₁ (hW T₁) hK₁ ∘L
            flipIntertwiner (hW T₁) l h₁₃ (hW T₃) hK₁₃) := by
  have := T.1.isFareyAction
  obtain ⟨A, h₂₃, h₁₃⟩ :=
    h₁.exists_isFlip_of_cornerCount_eq_zero exists_isFlip_of_square h₂ hkl h h'
  let T₃ : NondegenerateTriangulation G p cusp ι :=
    ⟨A, h₁.isNondegenerate_of_square h₂ h₁₃ hkl h h' T.2 T₁.2 T₂.2⟩
  refine ⟨T₃, h₁₃, h₂₃, fun K₁ K₂ K₁₃ K₂₃ hK₁ hK₂ hK₁₃ hK₂₃ => ?_⟩
  exact IsFlipChainOperator.exists_eq_smul (hW := hW) hħ hin
    (.flip k h₁ K₁ hK₁ (.flip l h₁₃ K₁₃ hK₁₃ (.refl T₃)))
    (.flip l h₂ K₂ hK₂ (.flip k h₂₃ K₂₃ hK₂₃ (.refl T₃)))

/-- Property: the relation of the pentagon.  Five flips at two edges with exactly one corner between
them lead back to the triangulation with the two indices exchanged, and their intertwiners compose
to the exchange of the two generators, up to a phase. -/
theorem flipIntertwiner_pentagon (hħ : 0 < ħ)
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι, T.1.IsHeisenbergRepresentation ħ lam (W T))
    (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    {T T₁ T₂ T₃ T₄ : NondegenerateTriangulation G p cusp ι} {k l : ι} (hkl : k ≠ l)
    (h₁ : T.1.IsFlip T₁.1 k) (h₂ : T₁.1.IsFlip T₂.1 l) (h₃ : T₂.1.IsFlip T₃.1 k)
    (h₄ : T₃.1.IsFlip T₄.1 l) (h : T.1.cornerCount k l + T.1.cornerCount l k = 1) :
    ∃ (T₅ : NondegenerateTriangulation G p cusp ι) (h₅ : T₄.1.IsFlip T₅.1 k),
      T₅.1 = T.1.reindex (Equiv.swap k l) ∧
      ∀ (K₁ : V T₁ ≃ₗᵢ[ℂ] V T) (K₂ : V T₂ ≃ₗᵢ[ℂ] V T₁) (K₃ : V T₃ ≃ₗᵢ[ℂ] V T₂)
        (K₄ : V T₄ ≃ₗᵢ[ℂ] V T₃) (K₅ : V T₅ ≃ₗᵢ[ℂ] V T₄) (J : V T ≃ₗᵢ[ℂ] V T₅)
        (hK₁ : T.1.IsMonomialIntertwiner k (W T) (W T₁) K₁)
        (hK₂ : T₁.1.IsMonomialIntertwiner l (W T₁) (W T₂) K₂)
        (hK₃ : T₂.1.IsMonomialIntertwiner k (W T₂) (W T₃) K₃)
        (hK₄ : T₃.1.IsMonomialIntertwiner l (W T₃) (W T₄) K₄)
        (hK₅ : T₄.1.IsMonomialIntertwiner k (W T₄) (W T₅) K₅),
        (∀ (i : ι) (t : ℝ) x, J (W T (t • Pi.single (Equiv.swap k l i) 1) x) =
          W T₅ (t • Pi.single i 1) (J x)) →
        ∃ z : Circle, ∀ x,
          flipIntertwiner (hW T) k h₁ (hW T₁) hK₁ (flipIntertwiner (hW T₁) l h₂ (hW T₂) hK₂
            (flipIntertwiner (hW T₂) k h₃ (hW T₃) hK₃ (flipIntertwiner (hW T₃) l h₄ (hW T₄) hK₄
              (flipIntertwiner (hW T₄) k h₅ (hW T₅) hK₅ (J x))))) = (z : ℂ) • x := by
  have := T.1.isFareyAction
  have hfold : ∀ i, ¬ T.1.IsFoldedEdge i := fun i hi =>
    isFoldedEdge_iff.1 hi (isNondegenerate_iff.1 T.2 i)
  obtain ⟨A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, a₅⟩ :=
    exists_flip_pentagon (hin T.1) hkl (hfold k) (hfold l) h
  obtain rfl := a₁.unique h₁
  obtain rfl := a₂.unique h₂
  obtain rfl := a₃.unique h₃
  obtain rfl := a₄.unique h₄
  rw [Equiv.symm_swap] at a₅
  refine ⟨⟨_, T.2.reindex _⟩, a₅, rfl, fun K₁ K₂ K₃ K₄ K₅ J hK₁ hK₂ hK₃ hK₄ hK₅ hJ => ?_⟩
  obtain ⟨z, hz⟩ := IsFlipChainOperator.exists_eq_smul (hW := hW) hħ hin
    (.relabel (Equiv.swap k l) rfl J hJ (.refl _))
    (.flip k h₁ K₁ hK₁ (.flip l h₂ K₂ hK₂ (.flip k h₃ K₃ hK₃ (.flip l h₄ K₄ hK₄
      (.flip k a₅ K₅ hK₅ (.refl _))))))
  refine ⟨z, fun x => (DFunLike.congr_fun hz (J x)).trans ?_⟩
  show (z : ℂ) • J.symm (J x) = (z : ℂ) • x
  rw [J.symm_apply_apply]

end Relations

section Existence

open scoped Manifold

universe u

/-- Example: every oriented punctured surface of negative Euler characteristic has points. -/
theorem exists_nondegenerateTriangulation {S Sbar : Type u} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S] {i : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface i g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (π : E → S)
      (cusp : C → Filter E) (ι : Type),
      InducesOrientation o π cusp ∧ Nonempty (NondegenerateTriangulation G π cusp ι) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, π, cusp, ι, _, _, T, hT, ho⟩ :=
    hS.exists_isNondegenerate_inducesOrientation hn hgn o
  exact ⟨G, C, ‹_›, ‹_›, ‹_›, E, ‹_›, ‹_›, ‹_›, π, cusp, ι, ho, ⟨⟨T, hT⟩⟩⟩

end Existence

section Sphere

/-- The character `exp (i a · v)` on `ℂ`. -/
def character (a : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp ((∑ e, a e * v e : ℝ) * Complex.I) • 1

/-- A line has no subspace but `0` and itself. -/
theorem submodule_complex (K : Submodule ℂ ℂ) : K = ⊥ ∨ K = ⊤ := by
  rcases eq_or_ne K ⊥ with h | h
  · exact Or.inl h
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine Or.inr (Submodule.eq_top_iff'.2 fun y => ?_)
    simpa [hx0] using K.smul_mem (y / x) hx

/-- Example: on the sphere with three punctures every character of the edges is a representation,
with the central character `∑ a e m_e` of its values on the ends. -/
theorem sphere_isHeisenbergRepresentation (ħ : ℝ) (a : Fin 3 → ℝ) :
    thricePuncturedSphere.IsHeisenbergRepresentation ħ
      (fun c => ∑ e, a e * (thricePuncturedSphere.cuspEndCount c e : ℝ)) (character a) := by
  refine ⟨inferInstance, fun v x => ?_, fun u v => ?_, fun x => ?_, fun s r _ => ?_,
    fun K _ _ => submodule_complex K, by simp⟩
  · simp only [character, smul_apply, one_apply_eq_self, norm_smul, Complex.norm_exp_ofReal_mul_I,
      one_mul]
  · simp only [character, adjacency_thricePuncturedSphere, Int.cast_zero, mul_zero,
      Finset.sum_const_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      smul_mul_smul_comm, mul_one, ← Complex.exp_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, Complex.ofReal_add, add_mul]
  · simp only [character, smul_apply, one_apply_eq_self, smul_eq_mul]
    fun_prop
  · rw [character]
    congr 4
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring

/-- Failure: it is not a representation with another central character. -/
theorem sphere_not_isHeisenbergRepresentation :
    ¬ thricePuncturedSphere.IsHeisenbergRepresentation 1 (fun _ => 1) (character 0) := by
  intro h
  have h1 := DFunLike.congr_fun (h.map_center {infty} (fun _ => Real.pi)
    (by simp [adjacency_thricePuncturedSphere])) (1 : ℂ)
  simp [character, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- Failure: neither the zero space nor two copies of a character is a representation. -/
theorem not_isHeisenbergRepresentation_dim (n : Fin 3) (hn : n ≠ 1) :
    ¬ thricePuncturedSphere.IsHeisenbergRepresentation 1 (fun _ => 0)
      (fun _ => (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
  intro h
  fin_cases n
  · have := h.nontrivial
    exact false_of_nontrivial_of_subsingleton (EuclideanSpace ℂ (Fin 0))
  · exact hn rfl
  · let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    rcases h.irreducible (ℂ ∙ x) (Submodule.closed_of_finiteDimensional _) (fun _ _ hy => hy)
      with h0 | h0
    · rw [Submodule.span_singleton_eq_bot] at h0
      simpa [x] using congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) h0
    · have := congrArg (fun K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) => Module.finrank ℂ K) h0
      simp [finrank_span_singleton (K := ℂ) (show x ≠ 0 by simp [x])] at this

/-- Value: the identity of `ℂ` intertwines along the flip at `0` exactly the characters `a` and
`(-a 0, a 1, a 2)`. -/
theorem sphere_isMonomialIntertwiner_iff (a b : Fin 3 → ℝ) :
    thricePuncturedSphere.IsMonomialIntertwiner 0 (character a) (character b)
      (LinearIsometryEquiv.refl ℂ ℂ) ↔ b 0 = -a 0 ∧ b 1 = a 1 ∧ b 2 = a 2 := by
  have himg : ∀ i, ∑ e, a e * thricePuncturedSphere.monomialImage 0 i e =
      if i = 0 then -a 0 else a i := by
    intro i
    fin_cases i <;>
      simp [monomialImage, adjacency_thricePuncturedSphere, Pi.single_apply]
  have hsingle : ∀ (c : Fin 3 → ℝ) (i : Fin 3) (t : ℝ),
      ∑ e, c e * (t • Pi.single i (1 : ℝ) : Fin 3 → ℝ) e = t * c i := fun c i t => by
    rw [Finset.sum_eq_single i] <;> simp +contextual [mul_comm]
  have hmono : ∀ (i : Fin 3) (t : ℝ),
      ∑ e, a e * (t • thricePuncturedSphere.monomialImage 0 i) e =
        t * if i = 0 then -a 0 else a i := fun i t => by
    rw [← himg i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simp; ring
  constructor
  · intro h
    have key : ∀ i, b i = if i = 0 then -a 0 else a i := by
      intro i
      by_contra hne
      set d := b i - if i = 0 then -a 0 else a i with hd
      have hd0 : d ≠ 0 := sub_ne_zero.2 hne
      have e : ∀ t : ℝ, Complex.exp ((t * b i : ℝ) * Complex.I) =
          Complex.exp ((t * if i = 0 then -a 0 else a i : ℝ) * Complex.I) := fun t => by
        have := h i t 1
        simp only [character, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
          LinearIsometryEquiv.coe_refl, id_eq, hsingle, hmono] at this
        exact this
      have e1 := e (Real.pi / d)
      have e2 : Complex.exp ((Real.pi / d * d : ℝ) * Complex.I) = 1 := by
        rw [show (Real.pi / d * d : ℝ) = Real.pi / d * b i -
            Real.pi / d * (if i = 0 then -a 0 else a i) by rw [hd]; ring,
          Complex.ofReal_sub, sub_mul, Complex.exp_sub, e1, div_self (Complex.exp_ne_zero _)]
      rw [div_mul_cancel₀ _ hd0, Complex.exp_pi_mul_I] at e2
      norm_num at e2
    exact ⟨key 0, key 1, key 2⟩
  · rintro ⟨h0, h1, h2⟩ i t x
    simp only [character, smul_apply, one_apply_eq_self, LinearIsometryEquiv.coe_refl, id_eq,
      hsingle, hmono]
    rw [show b i = if i = 0 then -a 0 else a i by fin_cases i <;> simp [h0, h1, h2]]

/-- Value: on a character the flip intertwiner is `Φ^ħ (a k)` times the monomial one. -/
theorem sphere_flipIntertwiner (ħ : ℝ) (a : Fin 3 → ℝ) (k : Fin 3)
    {T' : ModelTriangulation sanov Cusp (Fin 3)} (hk : thricePuncturedSphere.IsFlip T' k)
    {W' : (Fin 3 → ℝ) → ℂ →L[ℂ] ℂ} (hW' : T'.IsHeisenbergRepresentation ħ
      (fun c => ∑ e, a e * (thricePuncturedSphere.cuspEndCount c e : ℝ)) W') {K : ℂ ≃ₗᵢ[ℂ] ℂ}
    (hK : thricePuncturedSphere.IsMonomialIntertwiner k (character a) W' K) (x : ℂ) :
    flipIntertwiner (sphere_isHeisenbergRepresentation ħ a) k hk hW' hK x =
      fockGoncharovPhiLine ħ (a k) * K x := by
  rw [flipIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
  set hU := (sphere_isHeisenbergRepresentation ħ a).unitaryGroup k with hUdef
  have hval : ∀ t : ℝ, character a (t • Pi.single k 1) =
      Complex.exp ((t * a k : ℝ) * Complex.I) • 1 := fun t => by
    simp [character, Pi.single_apply, mul_comm]
  obtain ⟨⟨B, hB⟩, hf⟩ := (TrigPoly.exists_tendsto (fockGoncharovPhiLine ħ)).choose_spec
  have key : ∀ P : AddMonoidAlgebra ℂ ℝ, hU.trigOp P (K x) = TrigPoly.eval P (a k) • K x :=
    fun P => by
      induction P using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add P Q hP hQ => simp [hP, hQ, add_mul]
      | single t w => simp [UnitaryGroup.trigOp_single, TrigPoly.eval_single, hval, smul_smul]
  refine tendsto_nhds_unique (hU.tendsto_trigOp hB hf (K x)) ?_
  simp only [key, smul_eq_mul]
  exact (hf (a k)).mul_const (K x)

/-- Value: the exchange at the edge `0` of the sphere leaves the matrix zero: its two triangles
become self-folded inside the new loop. -/
theorem sphere_flip_adjacency {T' : ModelTriangulation sanov Cusp (Fin 3)}
    (hf : thricePuncturedSphere.IsFlip T' 0) (i j : Fin 3) : T'.adjacency i j = 0 := by
  classical
  have := thricePuncturedSphere.isFareyAction
  have hq := isLiftedSquare_thricePuncturedSphere
  have l0 : thricePuncturedSphere.label s(ofRat 0, ofRat 1) = some 0 := by
    rw [thricePuncturedSphere_label]; exact sphereLabel_zero_one
  have la : thricePuncturedSphere.label s(infty, ofRat 0) = some 2 := by
    rw [thricePuncturedSphere_label]; exact sphereLabel_infty_zero
  have lb : thricePuncturedSphere.label s(ofRat 0, ofRat (1 / 2)) = some 2 := by
    rw [thricePuncturedSphere_label]; exact sphereLabel_zero_half
  have lc : thricePuncturedSphere.label s(ofRat (1 / 2), ofRat 1) = some 1 := by
    rw [thricePuncturedSphere_label]; exact sphereLabel_half_one
  have ld : thricePuncturedSphere.label s(ofRat 1, infty) = some 1 := by
    rw [thricePuncturedSphere_label, sphereLabel_symm]; exact sphereLabel_infty_one
  have hq' := hf.isLiftedSquare hq l0
  have m0 : T'.label s(ofRat (1 / 2), infty) = some 0 := by
    rw [Sym2.eq_swap]
    exact hf.label_diagonal hq l0
  have cL := hq'.cornerCount_left m0 ((hf.2 _ 2 (by decide)).mp lb)
    ((hf.2 _ 1 (by decide)).mp ld)
  have cR := hq'.cornerCount_right m0 ((hf.2 _ 1 (by decide)).mp lc)
    ((hf.2 _ 2 (by decide)).mp la)
  have h12 := hf.cornerCount_add hq l0 la lb lc ld (h := 1) (k := 2) (by decide) (by decide)
  have h21 := hf.cornerCount_add hq l0 la lb lc ld (h := 2) (k := 1) (by decide) (by decide)
  simp [cornerCount_thricePuncturedSphere] at h12 h21
  fin_cases i <;> fin_cases j <;> simp [adjacency, cL, cR] <;> omega

/-- Value: so the trivial characters are representations on both sides of that exchange, and the
intertwiner is `Φ^ħ 0` times the monomial one, which is another operator. -/
theorem sphere_flipIntertwiner_zero :
    ∃ (T' : ModelTriangulation sanov Cusp (Fin 3)) (hk : thricePuncturedSphere.IsFlip T' 0)
      (hW' : T'.IsHeisenbergRepresentation 1
        (fun c => ∑ e, (0 : Fin 3 → ℝ) e * (thricePuncturedSphere.cuspEndCount c e : ℝ))
        (character 0))
      (hK : thricePuncturedSphere.IsMonomialIntertwiner 0 (character 0) (character 0)
        (LinearIsometryEquiv.refl ℂ ℂ)),
      flipIntertwiner (sphere_isHeisenbergRepresentation 1 0) 0 hk hW' hK 1 ≠ 1 := by
  obtain ⟨T', hk, -⟩ := exists_isFlip_thricePuncturedSphere
  have hW' : T'.IsHeisenbergRepresentation 1
      (fun c => ∑ e, (0 : Fin 3 → ℝ) e * (thricePuncturedSphere.cuspEndCount c e : ℝ))
      (character 0) :=
    ⟨inferInstance, fun v x => by simp [character],
      fun u v => by simp [character, sphere_flip_adjacency hk], fun x => by
        simp [character]; fun_prop,
      fun s r _ => by simp [character],
      fun K _ _ => submodule_complex K, by simp⟩
  refine ⟨T', hk, hW', (sphere_isMonomialIntertwiner_iff 0 0).2 (by simp), ?_⟩
  rw [sphere_flipIntertwiner]
  simp only [LinearIsometryEquiv.coe_refl, id_eq, mul_one, Pi.zero_apply]
  intro h
  simp only [fockGoncharovPhiLine, faddeevPhiLine, Real.sqrt_one] at h
  rw [dif_pos one_ne_zero] at h
  have h' : faddeevPhi 1 0 = 1 := by simpa using congrArg star h
  rw [StateIntegral.faddeevPhi_zero one_pos, show (Real.pi : ℂ) * I * (((1 : ℝ) : ℂ) ^ 2 +
    (((1 : ℝ) : ℂ) ^ 2)⁻¹) / 24 = ((Real.pi / 12 : ℝ) : ℂ) * I by push_cast; ring] at h'
  have := congrArg Complex.im h'
  rw [exp_ofReal_mul_I_im, one_im] at this
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' this

/-- Failure: every diagonal exchange of a triangulation of the sphere without self-folded
triangle gives a self-folded triangle. -/
theorem sphere_flip_not_mem (T T' : ModelTriangulation sanov Cusp (Fin 3))
    (hT : T.IsNondegenerate) (k : Fin 3) (hk : T.IsFlip T' k) :
    ¬ ∃ U : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3), U.1 = T' := by
  rintro ⟨U, rfl⟩
  classical
  have := T.isFareyAction
  have h0 := sphere_adjacency_eq_zero T
  have hz : ∀ d, (T.cuspEndCount d k : ℝ) = -(U.1.cuspEndCount d k : ℝ) := fun d => by
    have h := congrFun (hk.monomialMap_cuspEndCount
      (fun j => isNondegenerate_iff.1 hT j) (isNondegenerate_iff.1 U.2) d) k
    rw [monomialMap_apply] at h
    simp [h0] at h
    simp [h.1, h.2]
  obtain ⟨s, hs⟩ := T.exists_label_eq k
  induction s using Sym2.ind with
  | _ u v =>
    have h1 := hz u
    rw [T.cuspEndCount_eq u hs, if_pos (MulAction.mem_orbit_self u)] at h1
    have h2 : (0 : ℝ) ≤ (U.1.cuspEndCount u k : ℝ) := Nat.cast_nonneg _
    push_cast at h1
    split_ifs at h1 <;> linarith

/-- Value: on the sphere the trivial character represents every triangulation, whatever `ħ` is: the
adjacency matrices are zero. -/
theorem sphere_trivial_isHeisenbergRepresentation (ħ : ℝ)
    (T : ModelTriangulation sanov Cusp (Fin 3)) :
    T.IsHeisenbergRepresentation ħ (fun _ => 0) (fun _ => (1 : ℂ →L[ℂ] ℂ)) :=
  ⟨inferInstance, fun _ _ => rfl, fun _ _ => by simp [sphere_adjacency_eq_zero T],
    fun _ => continuous_const, fun _ _ _ => by simp,
    fun K _ _ => submodule_complex K, by simp⟩

variable {V : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
    (modelCusp sanov Cusp (Fin 3)) (Fin 3) → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ : ℝ} {lam : Cusp → ℝ} {W : ∀ T, (Fin 3 → ℝ) → V T →L[ℂ] V T}

/-- Value: on the sphere with three punctures no flip can be made, so a transformation without
change of indices stays at its point, with the identity as its operator. -/
theorem sphere_isFlipChainOperator
    (hW : ∀ T : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3), T.1.IsHeisenbergRepresentation ħ lam (W T))
    {w : List (Fin 3 ⊕ Equiv.Perm (Fin 3))}
    {T T' : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3)}
    {R : V T' →L[ℂ] V T} (h : IsFlipChainOperator hW w T T' R) (hw : ∀ σ, Sum.inr σ ∉ w) :
    ∃ e : T' = T, R = e ▸ ContinuousLinearMap.id ℂ (V T') := by
  cases h with
  | refl T => exact ⟨rfl, rfl⟩
  | @flip _ _ U _ k hk _ _ _ _ => exact (sphere_flip_not_mem _ U.1 T.2 k hk ⟨U, rfl⟩).elim
  | relabel σ _ _ _ _ => exact (hw σ (List.mem_cons_self ..)).elim

/-- Failure: no transformation without change of indices leaves a point of the sphere. -/
theorem sphere_chain_trivial (ħ : ℝ)
    (T T' : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3)) (R : ℂ →L[ℂ] ℂ)
    (w : List (Fin 3 ⊕ Equiv.Perm (Fin 3)))
    (h : IsFlipChainOperator (V := fun _ => ℂ)
      (fun U => sphere_trivial_isHeisenbergRepresentation ħ U.1) w T T' R)
    (hw : ∀ σ, Sum.inr σ ∉ w) : T' = T :=
  (sphere_isFlipChainOperator _ h hw).1

end Sphere

section Triangle

open _root_.FareySet.Polygon

/-- The triangle has no self-folded face. -/
theorem triangle_isNondegenerate : triangle.IsNondegenerate := by
  rw [isNondegenerate_iff]
  intro i
  rw [triangle_cornerCount]
  revert i
  decide

/-- Example: a single ideal triangle has representations, for any values at its three vertices. -/
theorem triangle_exists_representation {ħ : ℝ} (hħ : ħ ≠ 0) (lam : Fin 3 → ℝ) :
    ∃ (m : ℕ) (W : (Fin 3 → ℝ) → Schrodinger.L2 (Fin m) →L[ℂ] Schrodinger.L2 (Fin m)),
      triangle.IsHeisenbergRepresentation ħ lam W (hilbert := true) :=
  exists_representation hħ triangle_isNondegenerate fun g c => by rw [bot_smul_eq]

/-- Value: on the triangle the sum of the three generators is central and acts by half the sum of
the values at the vertices. -/
theorem triangle_representation_center {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ħ : ℝ} {lam : Fin 3 → ℝ} {W : (Fin 3 → ℝ) → H →L[ℂ] H}
    (hW : triangle.IsHeisenbergRepresentation ħ lam W) (t : ℝ) :
    W (fun _ => t) = cexp ((t * (lam 0 + lam 1 + lam 2) / 2 : ℝ) * I) • 1 := by
  classical
  have horb : ∀ x y : Fin 3, x ∈ MulAction.orbit (⊥ : Subgroup (Equiv.Perm (Fin 3))) y ↔ x = y :=
    fun x y => ⟨fun ⟨g, hg⟩ => by rw [← hg]; exact bot_smul_eq g y,
      fun h => h ▸ MulAction.mem_orbit_self x⟩
  have hv : (fun e => ∑ c, t / 2 * (triangle.cuspEndCount c e : ℝ)) = fun _ => t := by
    funext e
    have he : triangle.label s(e, e + 1) = some e := by
      rw [triangle_label]
      revert e
      decide
    simp only [triangle.cuspEndCount_eq _ he, horb, ← Finset.mul_sum]
    push_cast
    rw [Finset.sum_add_distrib]
    simp
    ring
  have h := hW.map_center Finset.univ (fun _ => t / 2) fun f => by
    simp only [congrFun hv _, triangle_adjacency]
    revert f
    simp [Fin.forall_fin_succ, Fin.sum_univ_three]
  rw [hv] at h
  rw [h]
  congr 4
  simp [Fin.sum_univ_three]
  ring

/-- Failure: for `ħ ≠ 0` the vector of a single vertex of the triangle is not central, so that no
representation lets all its multiples act by numbers. -/
theorem triangle_representation_vertex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ħ : ℝ} (hħ : ħ ≠ 0) {lam : Fin 3 → ℝ} {W : (Fin 3 → ℝ) → H →L[ℂ] H}
    (hW : triangle.IsHeisenbergRepresentation ħ lam W) (c : Fin 3) :
    ¬ ∀ t : ℝ, ∃ z : ℂ, W (t • fun e => (triangle.cuspEndCount c e : ℝ)) = z • 1 := by
  classical
  intro h
  have h1 := (representation_commute_iff hħ hW fun e => (triangle.cuspEndCount c e : ℝ)).1
    fun t u => by
      obtain ⟨z, hz⟩ := h t
      rw [hz]
      exact (Commute.one_left _).smul_left z
  have horb : ∀ x y : Fin 3, x ∈ MulAction.orbit (⊥ : Subgroup (Equiv.Perm (Fin 3))) y ↔ x = y :=
    fun x y => ⟨fun ⟨g, hg⟩ => by rw [← hg]; exact bot_smul_eq g y,
      fun h => h ▸ MulAction.mem_orbit_self x⟩
  have hc : ∀ e, (triangle.cuspEndCount c e : ℝ) =
      (if e = c then 1 else 0) + if e + 1 = c then 1 else 0 := fun e => by
    have he : triangle.label s(e, e + 1) = some e := by
      rw [triangle_label]
      revert e
      decide
    rw [triangle.cuspEndCount_eq _ he]
    simp only [horb]
    push_cast
    rfl
  have h2 := h1 c
  simp only [hc, triangle_adjacency, Fin.sum_univ_three] at h2
  revert h2
  fin_cases c <;> simp

end Triangle

section Torus

/-- The triangulations of the torus with one puncture without self-folded triangle. -/
abbrev TorusPoint :=
  NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
    (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)

/-- Every edge of every triangulation of the torus is inner. -/
theorem torus_inner (T : ModelTriangulation torusGroup Cusp (Fin 3)) (i : Fin 3) :
    T.IsInnerEdge i :=
  fun _ _ h => exists_sbtw_of_ne (T.isEdge_of_label_eq_some h).ne

/-- The torus has one puncture. -/
theorem torus_puncture (d : Cusp) : ∃! _j : Fin 1, d ∈ MulAction.orbit torusGroup infty :=
  ⟨0, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup infty d),
    fun _ _ => Subsingleton.elim _ _⟩

/-- The Farey triangulation is a point. -/
theorem torus_isNondegenerate : puncturedTorus.IsNondegenerate := by
  rw [isNondegenerate_iff]
  intro i
  rw [cornerCount_puncturedTorus]
  revert i
  decide

/-- The data of a central character on the torus. -/
theorem torus_systems {ħ : ℝ} (hħ : ħ ≠ 0) (a : ℝ) :
    ∃ (θ : ModelTriangulation torusGroup Cusp (Fin 3) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
      (W₀ : ModelTriangulation torusGroup Cusp (Fin 3) → (Fin 3 → ℝ) →
        Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1)),
      (∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W₀ T)) ∧
      (∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
        θ T' r = θ T (monomialMap T.signedAdjacency i r)) ∧
      (∀ T (α : Equiv.Perm (Fin 3)), ∀ r ∈ formRadical T.signedAdjacency,
        θ (T.reindex α) (r ∘ α) = θ T r) ∧
      (∀ T, T.IsNondegenerate → ∀ d, θ T (fun e => (T.cuspEndCount d e : ℝ)) = a) ∧
      ∀ φ : orderNormalizer torusGroup Cusp, ∀ T, ∀ r ∈ formRadical T.signedAdjacency,
        θ (φ • T) r = θ T r := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_centralCharacter torus_isNondegenerate (torus_inner _)
    torus_puncture (fun _ => a) (fun _ _ => rfl)
  choose W₀ hW₀ using fun T : ModelTriangulation torusGroup Cusp (Fin 3) =>
    exists_isCharacterSystem T.signedAdjacency_apply_eq_neg (θ T) hħ (N := 1) (by
      rw [finrank_formRadical torus_isNondegenerate (torus_inner _) torus_puncture]
      rfl)
  exact ⟨θ, W₀, hW₀, h1, h2, h3, fun φ => h4 φ fun _ => rfl⟩

/-- Example: for every character the triangulations of the torus have representations on the
Hilbert space `L²(ℝ)`. -/
theorem torus_exists_representations {ħ : ℝ} (hħ : ħ ≠ 0) (a : ℝ) :
    ∃ W : TorusPoint → (Fin 3 → ℝ) → Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1),
      ∀ T : TorusPoint,
        T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T) (hilbert := true) := by
  obtain ⟨θ, W₀, hW₀, -, -, h3, -⟩ := torus_systems hħ a
  exact ⟨fun T => W₀ T.1, fun T => isHeisenbergRepresentation_hilbert_iff.2 ⟨inferInstance,
    (hW₀ T.1).isHeisenbergRepresentation T.2 (h3 T.1 T.2)⟩⟩

/-- Failure: for every character the torus has a representation on a subspace of `L²(ℝ)` that is
not closed, and for want of completeness it is none with `hilbert`. -/
theorem torus_exists_incomplete {ħ : ℝ} (hħ : ħ ≠ 0) (a : ℝ) :
    ∃ (D : Submodule ℂ (Schrodinger.L2 (Fin 1))) (W : (Fin 3 → ℝ) → D →L[ℂ] D),
      puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => a) W ∧
        ¬ puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => a) W (hilbert := true) := by
  obtain ⟨θ, -, -, -, -, h3, -⟩ := torus_systems hħ a
  obtain ⟨D, W, hW, hD⟩ := FurtherTheory.WeylOrbit.exists_isCharacterSystem_incomplete
    puncturedTorus.signedAdjacency_apply_eq_neg (θ puncturedTorus) hħ (N := 1) (by
      rw [finrank_formRadical torus_isNondegenerate (torus_inner _) torus_puncture]
      rfl) (i := 0) (j := 1) (by
      rw [torus_isNondegenerate.signedAdjacency_apply, adjacency_puncturedTorus]
      decide)
  exact ⟨D, W, hW.isHeisenbergRepresentation torus_isNondegenerate (h3 _ torus_isNondegenerate),
    fun h => hD (h.complete rfl)⟩

/-- Value: on the torus `W (s δ₁) W (t δ₀) = exp (-4 π i ħ s t) W (t δ₀) W (s δ₁)`, and the vector
`2 (δ₀ + δ₁ + δ₂)` acts by the central character. -/
theorem torus_representation_values {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ħ a : ℝ} {W : (Fin 3 → ℝ) → H →L[ℂ] H}
    (hW : puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => a) W) (s t : ℝ) :
    W (s • Pi.single 1 1) * W (t • Pi.single 0 1) =
      Complex.exp ((-(4 * Real.pi * ħ * s * t) : ℝ) * Complex.I) •
        (W (t • Pi.single 0 1) * W (s • Pi.single 1 1)) ∧
    W (fun _ => 2 * t) = Complex.exp ((t * a : ℝ) * Complex.I) • 1 := by
  refine ⟨?_, ?_⟩
  · rw [representation_commute hW]
    congr 4
    simp [Fin.sum_univ_three, Pi.single_apply, adjacency_puncturedTorus]
    ring
  · classical
    have hcount : (fun e => (puncturedTorus.cuspEndCount infty e : ℝ)) = fun _ => 2 := by
      funext e
      obtain ⟨u, v, h⟩ := torusLabel_surj e
      rw [puncturedTorus.cuspEndCount_eq infty (a := u) (b := v) h,
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup infty u)),
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup infty v))]
      norm_num
    have := puncturedTorus.isFareyAction
    have h := hW.map_endCount (torus_inner _) infty t
    rw [hcount] at h
    rw [← h]
    congr 1
    funext e
    simp [mul_comm]

/-- Value: along the flip of the torus at `0` the generators `0`, `1`, `2` go to `-x₀`,
`x₁ + 2 x₀` and `x₂`. -/
theorem torus_isMonomialIntertwiner {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {W : (Fin 3 → ℝ) → H →L[ℂ] H}
    {W' : (Fin 3 → ℝ) → H' →L[ℂ] H'} {K : H' ≃ₗᵢ[ℂ] H}
    (hK : puncturedTorus.IsMonomialIntertwiner 0 W W' K) (t : ℝ) (x : H') :
    K (W' (t • Pi.single 0 1) x) = W ![-t, 0, 0] (K x) ∧
      K (W' (t • Pi.single 1 1) x) = W ![2 * t, t, 0] (K x) ∧
      K (W' (t • Pi.single 2 1) x) = W ![0, 0, t] (K x) := by
  have hf : ∀ i, (t • puncturedTorus.monomialImage 0 i : Fin 3 → ℝ) =
      ![![-t, 0, 0], ![2 * t, t, 0], ![0, 0, t]] i := fun i => by
    funext e
    fin_cases i <;> fin_cases e <;>
      simp [monomialImage, adjacency_puncturedTorus, mul_comm]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hK, hf] <;> rfl

/-- The flip of the torus at `1` has no self-folded triangle. -/
theorem torus_flip_isNondegenerate :
    ∃ T' : TorusPoint, puncturedTorus.IsFlip T'.1 1 := by
  classical
  obtain ⟨T', hf, -⟩ := exists_isFlip_puncturedTorus
  have h := hf.sum_cornerCount_self isLiftedSquare_puncturedTorus_one torusLabel_zero_one
    torusLabel_infty_zero torusLabel_zero_half torusLabel_half_one
    ((torusLabel_symm _ _).trans torusLabel_infty_one)
  refine ⟨⟨T', ?_⟩, hf⟩
  rw [isNondegenerate_iff] at *
  have h0 : ∑ j, puncturedTorus.cornerCount j j = 0 :=
    Finset.sum_eq_zero fun j _ => isNondegenerate_iff.1 torus_isNondegenerate j
  rw [h0] at h
  simp only [show ((0 : Fin 3) = 2) = False by decide, if_false, add_zero] at h
  exact fun i => Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)

/-- Example: on `L²(ℝ)` the torus has the representation with central character zero in which `x₁`
is multiplication by the variable `y` and `x₂` is `4 π i ħ d/dy`. -/
theorem torus_schrodinger {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ W : (Fin 3 → ℝ) → Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1),
      puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => 0) W (hilbert := true) ∧
      ∀ (t : ℝ) (f : Schrodinger.L2 (Fin 1)),
        ((W (t • Pi.single 1 1) f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
          Complex.exp ((t * y 0 : ℝ) * Complex.I) * f y) ∧
        (W (t • Pi.single 2 1) f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
          f fun i => y i - 4 * Real.pi * ħ * t := by
  obtain ⟨T', hf⟩ := torus_flip_isNondegenerate
  obtain ⟨h, -⟩ := exists_isMonomialIntertwiner_puncturedTorus hħ T'.2 hf
  refine ⟨_, isHeisenbergRepresentation_hilbert_iff.2 ⟨inferInstance, h⟩, fun t f => ⟨?_, ?_⟩⟩
  · filter_upwards [WeylSystem.coeFn_schrodinger _ f] with y hy
    rw [hy]
    simp [dotProduct]
    exact congrArg (f : (Fin 1 → ℝ) → ℂ) (add_zero y)
  · filter_upwards [WeylSystem.coeFn_schrodinger _ f] with y hy
    rw [hy]
    simp [dotProduct, Pi.add_def, sub_eq_add_neg]

variable {V : TorusPoint → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {ħ a : ℝ} {W : ∀ T, (Fin 3 → ℝ) → V T →L[ℂ] V T}

/-- Example: a flip of the torus is a transformation of one letter. -/
theorem torus_exists_chain (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T)) :
    ∃ (T T' : TorusPoint) (R : V T' →L[ℂ] V T),
      T.1 = puncturedTorus ∧ T ≠ T' ∧ IsFlipChainOperator hW [Sum.inl 1] T T' R := by
  have : Nonempty Cusp := ⟨infty⟩
  obtain ⟨θ, -, -, h1, -, h3, -⟩ := torus_systems hħ.ne' a
  obtain ⟨T', hf⟩ := torus_flip_isNondegenerate
  obtain ⟨K, hK, -⟩ := exists_monomialIntertwiner hħ
    (fun T => (hW T).isCharacterSystem T.2 (h3 T.1 T.2))
    h1 (T := ⟨puncturedTorus, torus_isNondegenerate⟩) (T' := T') hf
  exact ⟨⟨puncturedTorus, torus_isNondegenerate⟩, T', _, rfl,
    fun e => hf.1 (congrArg Subtype.val e), .flip 1 hf K hK (.refl T')⟩

/-- Value: on the torus the operators of the identity are the phases. -/
theorem torus_isMappingClassIntertwiner_refl (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T)) (T : TorusPoint) :
    (∃ u, IsMappingClassIntertwiner hW T (Homeomorph.refl _) u) ∧
      ∀ u, IsMappingClassIntertwiner hW T (Homeomorph.refl _) u →
        ∃ z : Circle, u = (z : ℂ) • 1 := by
  have := T.1.isFareyAction
  have : Nonempty Cusp := ⟨infty⟩
  obtain ⟨θ, W₀, hW₀, h1, h2, h3, h4⟩ := torus_systems hħ.ne' a
  have hWθ := fun T : TorusPoint =>
    (hW T).isCharacterSystem T.2 (h3 T.1 T.2)
  obtain ⟨P, -, heq, hval⟩ := exists_symmetryOperators hħ hW hWθ hW₀ h1 h2
    (fun φ _ => h4 φ) torus_inner T
  let J₁ : V T ≃ₗᵢ[ℂ] V T := LinearIsometryEquiv.refl ℂ _
  have hT1 : T.1 = ((1 : orderNormalizer torusGroup Cusp) • T.1).reindex 1 := by
    rw [one_smul]
    exact (reindex_one _).symm
  have hJ₁ : ∀ i (t : ℝ) x, J₁ (W T (t • Pi.single ((1 : Equiv.Perm (Fin 3)) i) 1) x) =
      W T (t • Pi.single i 1) (J₁ x) := fun _ _ _ => rfl
  refine ⟨⟨_, T, 1, 1, J₁, _, _, IsSymmetryOver.one, hT1, .refl T, hJ₁, rfl⟩, ?_⟩
  rintro u ⟨T', σ, Φ, J, R, l, hΦ, hT', hR, hJ, rfl⟩
  obtain ⟨z, hz⟩ := (hval 1 fun _ => rfl).2 T 1 J₁ _ _ hT1 (.refl T) hJ₁
  obtain ⟨w, hw⟩ := (hval Φ fun _ => rfl).2 T' σ J R l hT' hR hJ
  have hdeck : ∀ A : ModelTriangulation torusGroup Cusp (Fin 3), Φ • A = (1 : orderNormalizer
      torusGroup Cusp) • A := by
    obtain ⟨ψ, hψ, hc⟩ := hΦ
    have hq := T.1.isQuotientCoveringMap
    have := hq.toContinuousConstSMul
    obtain ⟨e₀⟩ : Nonempty (ModelCover torusGroup Cusp (Fin 3)) := PathConnectedSpace.nonempty
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 (hψ e₀))
    have hlift : (fun e => g • e) = ψ :=
      hq.isCoveringMap.eq_of_comp_eq (continuous_const_smul g) ψ.continuous
        (funext fun e => by
          simp only [Function.comp_apply, hψ]
          exact hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) e₀ hg
    intro A
    have hg : Φ = (smulPerm g : orderNormalizer torusGroup Cusp) := Subtype.ext <| Equiv.ext
      fun c => by
        by_contra hne
        have hd := T.1.disjoint_cusp _ _ hne
        rw [← hc, ← hlift] at hd
        rw [show (smulPerm g : orderNormalizer torusGroup Cusp).1 c = g • c from rfl,
          ← T.1.map_smul_cusp g c, disjoint_self] at hd
        have := T.1.cusp_neBot c
        exact Filter.map_neBot.ne hd
    rw [hg, one_smul, IdealTriangulation.smulPerm_smul]
  obtain ⟨v, hv⟩ := heq Φ 1 (fun _ => rfl) (fun _ => rfl) hdeck
  refine ⟨w⁻¹ * (v * z), ContinuousLinearMap.ext fun x => ?_⟩
  have e : (w : ℂ) • R (J x) = ((v : ℂ) * z) • x := by
    rw [← hw, hv, hz, smul_smul]
    rfl
  show R (J x) = ((w⁻¹ * (v * z) : Circle) : ℂ) • x
  rw [Circle.coe_mul, Circle.coe_mul, mul_smul, ← e, smul_smul, ← Circle.coe_mul,
    inv_mul_cancel, Circle.coe_one, one_smul]

/-- Value: on the torus a flip and the flip back compose to a phase, whatever monomial intertwiners
are taken. -/
theorem torus_flipIntertwiner_back (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T)) (T T' : TorusPoint)
    (k : Fin 3) (hk : T.1.IsFlip T'.1 k) (K : V T' ≃ₗᵢ[ℂ] V T) (K' : V T ≃ₗᵢ[ℂ] V T')
    (hK : T.1.IsMonomialIntertwiner k (W T) (W T') K)
    (hK' : T'.1.IsMonomialIntertwiner k (W T') (W T) K') :
    ∃ z : Circle, flipIntertwiner (hW T) k hk (hW T') hK ∘L
      flipIntertwiner (hW T') k hk.symm (hW T) hK' = (z : ℂ) • 1 := by
  have hchain : IsFlipChainOperator hW [Sum.inl k, Sum.inl k] T T
      (flipIntertwiner (hW T) k hk (hW T') hK ∘L flipIntertwiner (hW T') k hk.symm (hW T) hK') :=
    .flip k hk K hK (.flip k hk.symm K' hK' (.refl T))
  refine (torus_isMappingClassIntertwiner_refl hħ hW T).2 _
    ⟨T, 1, 1, LinearIsometryEquiv.refl ℂ _, _, _, IsSymmetryOver.one, ?_, hchain,
      fun _ _ _ => rfl, ?_⟩
  · show T.1 = ((1 : orderNormalizer torusGroup Cusp) • T.1).reindex 1
    rw [one_smul, reindex_one]
  · exact ContinuousLinearMap.ext fun x => rfl

/-- Example: every change of indices of a triangulation of the torus is a transformation of one
letter, and its operator carries the generator of `i` to that of `σ i`. -/
theorem torus_exists_relabel (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
    (T : TorusPoint) (σ : Equiv.Perm (Fin 3)) :
    ∃ (T' : TorusPoint) (R : V T' →L[ℂ] V T), T'.1 = T.1.reindex σ ∧
      IsFlipChainOperator hW [Sum.inr σ] T T' R ∧
        ∀ (i : Fin 3) (t : ℝ) x,
          R (W T' (t • Pi.single i 1) x) = W T (t • Pi.single (σ i) 1) (R x) := by
  have : Nonempty Cusp := ⟨infty⟩
  obtain ⟨θ, -, -, -, h2, h3, h4⟩ := torus_systems hħ.ne' a
  have hWθ := fun T : TorusPoint =>
    (hW T).isCharacterSystem T.2 (h3 T.1 T.2)
  let T' : TorusPoint := ⟨T.1.reindex σ, T.2.reindex σ⟩
  have hT' : T'.1 = ((1 : orderNormalizer torusGroup Cusp) • T.1).reindex σ := by rw [one_smul]
  obtain ⟨J, hJ, -⟩ := exists_transport hħ hWθ h2 (fun A => h4 1 A) hT'
  refine ⟨T', _, rfl, .relabel σ rfl J hJ (.refl T'), fun i t x => J.injective ?_⟩
  show J (J.symm _) = J (W T _ (J.symm x))
  rw [J.apply_symm_apply, hJ, J.apply_symm_apply]

/-- Value: where the generator of the edge `1` of the torus is multiplication by the variable `y` of
`L²(ℝ)`, the flip intertwiner takes `f` to the product of `Φ^ħ(y)` and the image of `f` by the
monomial intertwiner. -/
theorem torus_flipIntertwiner {ħ a : ℝ} {T' : ModelTriangulation torusGroup Cusp (Fin 3)}
    (hk : puncturedTorus.IsFlip T' 1)
    {W W' : (Fin 3 → ℝ) → Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1)}
    (hW : puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => a) W)
    (hW' : T'.IsHeisenbergRepresentation ħ (fun _ => a) W')
    {K : Schrodinger.L2 (Fin 1) ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin 1)}
    (hK : puncturedTorus.IsMonomialIntertwiner 1 W W' K)
    (hx : ∀ t : ℝ, W (t • Pi.single 1 1) = Schrodinger.positionGroup 0 t)
    (f : Schrodinger.L2 (Fin 1)) :
    (flipIntertwiner hW 1 hk hW' hK f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume]
      fun y => fockGoncharovPhiLine ħ (y 0) * K f y :=
  Schrodinger.coeFn_functionalCalculus_phase (hW.unitaryGroup 1) (a := ⟨fun y => y 0, by fun_prop⟩)
    hx _ (K f)

/-- Example: for a flip of the torus and the character zero there are representations on `L²(ℝ)`
with the reflection followed by a Gaussian as monomial intertwiner, and the flip intertwiner is
`f ↦ Φ^ħ(y) exp (i y² / 4πħ) f(-y)`. -/
theorem torus_exists_flipIntertwiner (hħ : 0 < ħ) :
    ∃ (T' : TorusPoint) (W W' : (Fin 3 → ℝ) →
        Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1))
      (hW : puncturedTorus.IsHeisenbergRepresentation ħ (fun _ => 0) W)
      (K : Schrodinger.L2 (Fin 1) ≃ₗᵢ[ℂ] Schrodinger.L2 (Fin 1))
      (hK : puncturedTorus.IsMonomialIntertwiner 1 W W' K) (hk : puncturedTorus.IsFlip T'.1 1)
      (hW' : T'.1.IsHeisenbergRepresentation ħ (fun _ => 0) W'),
        (∀ f, (K f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
          Complex.exp ((y 0 ^ 2 / (4 * Real.pi * ħ) : ℝ) * Complex.I) * f (-y)) ∧
        ∀ f, (flipIntertwiner hW 1 hk hW' hK f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
          fockGoncharovPhiLine ħ (y 0) *
            (Complex.exp ((y 0 ^ 2 / (4 * Real.pi * ħ) : ℝ) * Complex.I) * f (-y)) := by
  obtain ⟨T', hf⟩ := torus_flip_isNondegenerate
  obtain ⟨h, h', K, hK, hval⟩ := exists_isMonomialIntertwiner_puncturedTorus hħ.ne' T'.2 hf
  refine ⟨T', _, _, h, K, hK, hf, h', hval, fun f => ?_⟩
  have hx : ∀ t : ℝ, WeylSystem.schrodinger
      ((fun _ => (t • Pi.single 1 1 : Fin 3 → ℝ) 1 - (t • Pi.single 1 1 : Fin 3 → ℝ) 0 : Fin 1 → ℝ),
        (fun _ => -(4 * Real.pi * ħ) *
          ((t • Pi.single 1 1 : Fin 3 → ℝ) 2 - (t • Pi.single 1 1 : Fin 3 → ℝ) 0) : Fin 1 → ℝ)) =
      Schrodinger.positionGroup 0 t := fun t => by
    refine ContinuousLinearMap.ext fun g => Lp.ext ?_
    refine (WeylSystem.coeFn_schrodinger _ g).trans
      (Filter.EventuallyEq.trans (.of_forall fun y => ?_) (Schrodinger.coeFn_phase _ g).symm)
    simp [dotProduct]
    exact congrArg (g : (Fin 1 → ℝ) → ℂ) (add_zero y)
  filter_upwards [torus_flipIntertwiner hf h h' hK hx f, hval f] with y h1 h2
  rw [h1, h2]

/-- Value: the homeomorphism of the torus under `z ↦ z + 1`, which carries the edge `i + 1` to the
edge `i`, has an operator `u` with `u x_{i+1} = x_i u` and none with `u x_i = x_{i+1} u`. -/
theorem torus_isMappingClassIntertwiner_lift (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
    (T : TorusPoint) (hT : T.1 = puncturedTorus) :
    ∃ (φ : ModelSurface torusGroup Cusp (Fin 3) ≃ₜ ModelSurface torusGroup Cusp (Fin 3))
        (Φ : Equiv.Perm Cusp),
      IsSymmetryOver (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) φ Φ ∧
      (∀ c, Φ c = ModularGroup.T • c) ∧
      (∃ u, IsMappingClassIntertwiner hW T φ u ∧ ∀ (i : Fin 3) (t : ℝ) x,
        u (W T (t • Pi.single (i + 1) 1) x) = W T (t • Pi.single i 1) (u x)) ∧
      ∀ u, IsMappingClassIntertwiner hW T φ u → ¬ ∀ (i : Fin 3) (t : ℝ) x,
        u (W T (t • Pi.single i 1) x) = W T (t • Pi.single (i + 1) 1) (u x) :=
  let ⟨φ, Φ, hΦ, hT, ⟨u, hu, h, _⟩, h'⟩ := exists_mappingClassIntertwiner_puncturedTorus hħ hW T hT
  ⟨φ, Φ, hΦ, hT, ⟨u, hu, h⟩, h'⟩

/-- Value: the translation `z ↦ z + 1` of the torus has an operator `u` with `u x_{i+1} = x_i u`,
unique up to a phase, and none with `u x_i = x_{i+1} u`. -/
theorem torus_isMappingClassIntertwiner_translation (hħ : 0 < ħ)
    (hW : ∀ T : TorusPoint, T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
    (T : TorusPoint) (hT : T.1 = puncturedTorus) :
    ∃ φ : ModelSurface torusGroup Cusp (Fin 3) ≃ₜ ModelSurface torusGroup Cusp (Fin 3),
      (∃ u, IsMappingClassIntertwiner hW T φ u ∧
        (∀ (i : Fin 3) (t : ℝ) x,
          u (W T (t • Pi.single (i + 1) 1) x) = W T (t • Pi.single i 1) (u x)) ∧
        ∀ u', IsMappingClassIntertwiner hW T φ u' → ∃ z : Circle, u' = (z : ℂ) • u) ∧
      ∀ u, IsMappingClassIntertwiner hW T φ u →
        ¬ ∀ (i : Fin 3) (t : ℝ) x,
          u (W T (t • Pi.single i 1) x) = W T (t • Pi.single (i + 1) 1) (u x) :=
  let ⟨φ, _, _, _, h⟩ := exists_mappingClassIntertwiner_puncturedTorus hħ hW T hT
  ⟨φ, h⟩

/-- Value: a triangulation with a self-folded triangle is no point, though others of its edges
are not folded. -/
theorem sphere_folded_not_mem :
    ∃ T : ModelTriangulation sanov Cusp (Fin 3), (∃ i, ¬ T.IsFoldedEdge i) ∧
      ¬ ∃ U : NondegenerateTriangulation sanov (modelProj sanov Cusp (Fin 3))
        (modelCusp sanov Cusp (Fin 3)) (Fin 3), U.1 = T := by
  obtain ⟨T', hf, -⟩ := exists_isFlip_thricePuncturedSphere
  have hnd : thricePuncturedSphere.IsNondegenerate := by
    rw [isNondegenerate_iff]
    intro i
    simp [cornerCount_thricePuncturedSphere]
  refine ⟨T', ⟨0, fun h => ?_⟩, sphere_flip_not_mem _ _ hnd 0 hf⟩
  exact isFoldedEdge_iff.1 h (cornerCount_self_of_isFlip hf.symm)

/-- Example: the triangulation of the torus is a point, and so is its flip. -/
theorem torus_mem :
    ∃ T T' : TorusPoint, T.1 = puncturedTorus ∧ puncturedTorus.IsFlip T'.1 1 ∧ T ≠ T' := by
  obtain ⟨T', hf⟩ := torus_flip_isNondegenerate
  exact ⟨⟨puncturedTorus, torus_isNondegenerate⟩, T', rfl, hf,
    fun e => hf.1 (congrArg Subtype.val e)⟩

end Torus

end FareySet.MappingClassOperatorTests

end
