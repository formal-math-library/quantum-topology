import Canon.Topology.Knot.FiniteType.LieWeightSystem.Universal
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.StdBasis

noncomputable section

open scoped TensorProduct
open JacobiDiagram (HalfEdge)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1
local notation "ω" => (Sum.inl (Fin.mk 0 Nat.one_pos) :
  Fin (TangleSkeleton.circles 𝕎) ⊕ Fin (TangleSkeleton.arcs 𝕎))

namespace LinearChordDiagram

/-- The curve obtained from the Wilson loop of `D` by resolving each chord `c` (named by its
first endpoint) as `r c` says: `none` deletes it, `some false` doubles it by two parallel
strands, `some true` by two crossed strands. The loop runs from `(p, true)` to `(p + 1, false)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.8, p. 178,
unnumbered.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.9, p. 180,
unnumbered.
Catalogue: qt-def-state-of-a-chord-diagram-for-the-sln-weight-system. -/
def resolutionCurve (D : LinearChordDiagram) (r : ℕ → Option Bool) :
    SimpleGraph (Fin (2 * D.degree + 1) × Bool) :=
  .fromRel fun u v =>
    (u.2 ∧ v = (u.1 + 1, false)) ∨
    (v.1 = u.1 ∧ v.2 = !u.2 ∧ (D.pair u.1 = u.1 ∨ r (min u.1 (D.pair u.1)) = none)) ∨
    ((u.1 : ℕ) < D.pair u.1 ∧ (v.1 : ℕ) = D.pair u.1 ∧ ∃ t, r u.1 = some t ∧ (v.2 = u.2 ↔ t))

/-- A state for the `𝔰𝔩_N` weight system: a function on the chords with values in
`{1, -1/N}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.8, p. 178,
unnumbered.
Catalogue: qt-def-state-of-a-chord-diagram-for-the-sln-weight-system. -/
def SlState (N : ℕ) (D : LinearChordDiagram) : Type :=
  {σ : D.firstEnds → ℚ // ∀ c, σ c = 1 ∨ σ c = -1 / N}

/-- The curve of an `𝔰𝔩_N` state: a chord with `σ c = 1` is doubled by parallel strands (the
`𝔤𝔩_N` resolution), a chord with `σ c = -1/N` is deleted.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.8, p. 178,
unnumbered.
Catalogue: qt-def-state-of-a-chord-diagram-for-the-sln-weight-system. -/
def SlState.curve {N : ℕ} {D : LinearChordDiagram} (σ : D.SlState N) :
    SimpleGraph (Fin (2 * D.degree + 1) × Bool) :=
  D.resolutionCurve fun c =>
    if h : c ∈ D.firstEnds then (if σ.1 ⟨c, h⟩ = 1 then some false else none) else none

/-- A state for the `𝔰𝔬_N` weight system: a function on the chords with values in
`{1/2, -1/2}`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.9, p. 180,
unnumbered.
Catalogue: qt-def-state-of-a-chord-diagram-for-the-son-weight-system. -/
def SoState (D : LinearChordDiagram) : Type :=
  {σ : D.firstEnds → ℚ // ∀ c, σ c = 1 / 2 ∨ σ c = -1 / 2}

/-- The curve of an `𝔰𝔬_N` state: a chord with `σ c = 1/2` is doubled by parallel strands, a
chord with `σ c = -1/2` by crossed strands.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.9, p. 180,
unnumbered.
Catalogue: qt-def-state-of-a-chord-diagram-for-the-son-weight-system. -/
def SoState.curve {D : LinearChordDiagram} (σ : D.SoState) :
    SimpleGraph (Fin (2 * D.degree + 1) × Bool) :=
  D.resolutionCurve fun c =>
    if h : c ∈ D.firstEnds then some (decide (σ.1 ⟨c, h⟩ = -1 / 2)) else none

end LinearChordDiagram

namespace JacobiDiagram

/-- A state for the standard `𝔰𝔬_N` weight system on a closed diagram: a sign on each internal
edge (each edge of `C`; the Wilson loop is not made of edges).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.2.6, prose.
Catalogue: qt-def-state-for-the-standard-son-weight-system. -/
def SoEdgeState (C : JacobiDiagram 𝕎 Empty) : Type :=
  C.ends.image (fun h => s(h, C.pair h)) → ℤˣ

/-- The curve of a state `s`: every half-edge `h` and the base point (`none`) split into two
half-points; an edge is doubled by parallel strands if `s = 1`, by crossed strands if `s = -1`;
at a trivalent vertex (slots `0 → 1 → 2` counterclockwise, the diagram to the left of the Wilson
loop) the lines are joined in the planar fashion: the line leaving slot `k + 1` joins the line
arriving at slot `k`; the Wilson loop runs from the base point through the feet in order.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.2.6, prose.
Catalogue: qt-def-state-for-the-standard-son-weight-system. -/
def SoEdgeState.curve {C : JacobiDiagram 𝕎 Empty} (s : C.SoEdgeState) :
    SimpleGraph (Option C.ends × Bool) :=
  let pos : Option C.ends → WithBot ℕ := fun
    | some ⟨.foot _ t, _⟩ => (t : WithBot ℕ)
    | _ => ⊥
  let onLoop : Option C.ends → Prop := fun w => ∀ h : C.ends, w = some h → h.1.isInner = false
  .fromRel fun u v =>
    (∃ e : C.ends.image (fun h => s(h, C.pair h)), ∃ h : C.ends, e.1 = s(h.1, C.pair h.1) ∧
      u.1 = some h ∧ v.1.map (·.1) = some (C.pair h) ∧ (v.2 = u.2 ↔ s e = -1)) ∨
    (u.2 ∧ v.2 = false ∧ ∃ h h' : C.ends, u.1 = some h ∧ v.1 = some h' ∧
      (match h.1, h'.1 with
        | .inner w k, .inner w' k' => w == w' && k == k' + 1
        | _, _ => false) = true) ∨
    (u.2 ∧ v.2 = false ∧ onLoop u.1 ∧ onLoop v.1 ∧
      ((pos u.1 < pos v.1 ∧ ∀ w, onLoop w → pos w ≤ pos u.1 ∨ pos v.1 ≤ pos w) ∨
        (v.1 = none ∧ ∀ w, onLoop w → pos w ≤ pos u.1)))

variable (n K : Type*) [Fintype n] [DecidableEq n] [Field K]

/-- The universal `𝔤𝔩_N` weight system `ϕ_{𝔤𝔩_N}(C) ∈ U(𝔤𝔩_N)` of a closed diagram: the
tensor-contraction weight system of `𝔤𝔩_N` with the trace form `⟨e_ij, e_kl⟩ = δ_il δ_jk`, in
the matrix-unit basis.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.2.4, unnumbered.
Catalogue: qt-con-universal-gln-weight-system-via-graphical-tensor-calculus. -/
def glLieWeight (C : JacobiDiagram 𝕎 Empty) : UniversalEnvelopingAlgebra K (Matrix n n K) :=
  C.lieWeight (LieModule.traceForm K (Matrix n n K) (n → K))
    ⟨fun x hx => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hx (Matrix.single j i 1),
     fun y hy => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_single_mul, smul_eq_mul, one_mul] using hy (Matrix.single j i 1)⟩
    ⟨LieModule.traceForm_comm K (Matrix n n K) (n → K)⟩ (Matrix.stdBasis K n n)

/-- The `𝔤𝔩_N` weight system `ρ_{𝔤𝔩_N}(O) ∈ S(𝔤𝔩_N)` of an open diagram: the recipe of
`glLieWeight` with the matrix units commuting.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.3.4, p. 195.
Catalogue: qt-con-the-universal-gln-weight-system-rho-gln-for-open-jacobi-diag. -/
def glOpenLieWeight (O : JacobiDiagram (.twist 0) Unit) : SymmetricAlgebra K (Matrix n n K) :=
  O.openLieWeight (LieModule.traceForm K (Matrix n n K) (n → K))
    ⟨fun x hx => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_mul_single, MulOpposite.op_one, one_smul] using hx (Matrix.single j i 1),
     fun y hy => Matrix.ext fun i j => by
      simpa only [Matrix.zero_apply, LieModule.traceForm_apply_apply, LieModule.toEnd_matrix,
        LieEquiv.coe_coe, lieEquivMatrix'_symm_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
        Matrix.trace_single_mul, smul_eq_mul, one_mul] using hy (Matrix.single j i 1)⟩
    ⟨LieModule.traceForm_comm K (Matrix n n K) (n → K)⟩ (Matrix.stdBasis K n n)

end JacobiDiagram

namespace Matrix

variable (n K : Type*) [Fintype n] [DecidableEq n] [Field K]

/-- The structure tensor of `𝔤𝔩_N` with the trace form, in matrix units `e_ij`:
`J = ∑_{i,j,k} (e_ji ⊗ e_kj ⊗ e_ik - e_ji ⊗ e_ik ⊗ e_kj) ∈ 𝔤𝔩_N^{⊗3}`, the bracket with its two
`𝔤𝔩_N*` factors carried to `𝔤𝔩_N` by `e_ij* = e_ji`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §6.1.7, p. 176-177,
unnumbered.
Catalogue: qt-con-the-lie-algebra-gln-with-its-standard-representation-trace-f. -/
def glStructureTensor : Matrix n n K ⊗[K] Matrix n n K ⊗[K] Matrix n n K :=
  ∑ i : n, ∑ j : n, ∑ k : n,
    ((single j i (1 : K) ⊗ₜ[K] single k j (1 : K)) ⊗ₜ[K] single i k (1 : K) -
      (single j i (1 : K) ⊗ₜ[K] single i k (1 : K)) ⊗ₜ[K] single k j (1 : K))

/-- The generator `c₀ = N ∈ U(𝔤𝔩_N)`, extending the Casimir elements `c_1, …, c_N`; drawn as a
circle with no marked points.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, pp. 188-189, prose.
Catalogue: qt-def-gl-as-a-direct-limit-of-gl-n. -/
def generalizedCasimirZero : UniversalEnvelopingAlgebra K (Matrix n n K) :=
  algebraMap K _ (Fintype.card n)

end Matrix

/-- `𝔤𝔩_∞ = lim 𝔤𝔩_N`: the Lie algebra of endomorphisms of `R^{(ℕ)}` spanned by the
elementary matrices `e_ij` (`e_ij e_k = δ_jk e_i`), the union of the corners `𝔤𝔩_N`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, pp. 188-189, prose.
Catalogue: qt-def-gl-as-a-direct-limit-of-gl-n. -/
def LieAlgebra.glInfinity (R : Type*) [CommRing R] : LieSubalgebra R (Module.End R (ℕ →₀ R)) :=
  LieSubalgebra.lieSpan R _
    (Set.range fun ij : ℕ × ℕ => Finsupp.lsingle ij.1 ∘ₗ Finsupp.lapply ij.2)
