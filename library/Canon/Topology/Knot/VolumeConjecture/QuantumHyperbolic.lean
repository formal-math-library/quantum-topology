import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Topology.ThreeManifold.QuantumInvariant.Basic
import Canon.RingTheory.KTheory.Bloch
import Canon.Topology.Knot.ColoredJones.Kashaev
import Canon.Topology.Knot.VolumeConjecture
import Canon.Skein.CharacterVariety.APolynomial
import Canon.Topology.Triangulation.Ideal
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

/-!
# Decorated triangulations and their scissors congruence classes

The Bloch-like groups of Baseilhac and Benedetti, built on charged tetrahedra with a cocycle or with
ideal vertices, and the classes in them of a decorated triangulation of a 3-manifold with a link.

The quantum hyperbolic state sums are in `Canon.QuantumHyperbolic.StateSum`: the symmetrised quantum
dilogarithm of a charged tetrahedron is `QuantumHyperbolic.symDilog`, the normalised sum over the
states of a triangulation is `QuantumHyperbolic.stateSum`, and Kashaev's invariant of a link is
`Kashaev.ofLink`.
-/

noncomputable section

open Complex Finsupp Filter Topology
open scoped Manifold
open scoped Real MatrixGroups Matrix

/-- An integral charge on a branched tetrahedron: an integer `c j k` on each edge `{j, k}`, equal on
opposite edges, the three pairs of opposite edges summing to `1`; the diagonal values are `0`, so
a charge is determined by its values on the six edges.
See more: ohtsuki-problems-invariants, §7.4, p. 485, prose.
Catalogue: qt-def-d-triangulation-of-a-decorated-3-manifold-link-bundle-triple. -/
structure IntegralCharge where
  /-- The charge of the edge `{j, k}`. -/
  toFun : Fin 4 → Fin 4 → ℤ
  symm : ∀ j k, toFun j k = toFun k j
  diag : ∀ j, toFun j j = 0
  opposite : toFun 0 1 = toFun 2 3 ∧ toFun 0 2 = toFun 1 3 ∧ toFun 0 3 = toFun 1 2
  sum_eq_one : toFun 0 1 + toFun 0 2 + toFun 0 3 = 1

/-- Charges `c k` on the faces `k` of the 4-simplex form a charged 2-3 transit with two-tetrahedron
side `{i, j}` (so the three tetrahedra `k ∉ {i, j}` surround the central edge `{i, j}`): every other
edge has the same total charge on both sides, and the central edge has total charge `2`.
`C k a b` is the charge in face `k` of the edge `{a, b}` of the 4-simplex.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def IntegralCharge.IsTransit (i j : Fin 5) (c : Fin 5 → IntegralCharge) : Prop :=
  i ≠ j ∧ ∃ C : Fin 5 → Fin 5 → Fin 5 → ℤ,
    (∀ k a b, (c k).toFun a b = C k (k.succAbove a) (k.succAbove b)) ∧
    ∀ a b, a ≠ b → ∑ k ∈ Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b),
      (if k = i ∨ k = j then 1 else -1) * C k a b =
        if ({a, b} : Finset (Fin 5)) = {i, j} then -2 else 0

/-- A D-tetrahedron: a branched tetrahedron with a full `B`-valued 1-cocycle `z` (`z j k ∈ B`,
`z j k * z k l = z j l`, and `z j k` moves `0 ∈ P¹`, i.e. `z j k 0 1 ≠ 0`, for `j ≠ k`) and an
integral charge.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
structure DTetrahedron where
  /-- The value in `SL(2, ℂ)` of the cocycle on the edge `j → k`. -/
  cocycle : Fin 4 → Fin 4 → SL(2, ℂ)
  lower_eq_zero : ∀ j k, (cocycle j k).1 1 0 = 0
  cocycle_mul : ∀ j k l, cocycle j k * cocycle k l = cocycle j l
  full : ∀ j k, j ≠ k → (cocycle j k).1 0 1 ≠ 0
  /-- The integral charge of the tetrahedron. -/
  charge : IntegralCharge

/-- A charged branched hyperbolic ideal tetrahedron: four distinct ideal vertices in `P¹(ℂ)`, in
branching order, and an integral charge.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
structure ChargedIdealTetrahedron where
  /-- Homogeneous coordinates of the ideal vertices. -/
  vertex : Fin 4 → Fin 2 → ℂ
  vertex_ne : Pairwise fun j k => BlochGroup.det2 (vertex j) (vertex k) ≠ 0
  /-- The integral charge of the tetrahedron. -/
  charge : IntegralCharge

namespace ChargedIdealTetrahedron

/-- `T'` is congruent to `T`: same charge, and vertices moved by an isometry `g ∈ SL(2, ℂ)` of
`H³` (up to rescaling the homogeneous coordinates of each vertex).
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def Congruent (T T' : ChargedIdealTetrahedron) : Prop :=
  T'.charge = T.charge ∧ ∃ (g : SL(2, ℂ)) (c : Fin 4 → ℂˣ),
    ∀ j, T'.vertex j = (c j : ℂ) • (g.1 *ᵥ T.vertex j)

/-- The faces `T k` of an ideal 4-simplex with vertices `v`, charged as a 2-3 transit with
two-tetrahedron side `{i, j}`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def IsTransit (i j : Fin 5) (T : Fin 5 → ChargedIdealTetrahedron) : Prop :=
  (∃ v : Fin 5 → Fin 2 → ℂ, ∀ k l, (T k).vertex l = v (k.succAbove l)) ∧
    IntegralCharge.IsTransit i j fun k => (T k).charge

/-- The charged ideal tetrahedron with vertices `g j · 0 ∈ P¹(ℂ)`, for `g j ∈ SL(2, ℂ)` such that
`(g j)⁻¹ g k` moves `0` whenever `j ≠ k`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def ofSL (g : Fin 4 → SL(2, ℂ)) (hg : Pairwise fun j k => ((g j)⁻¹ * g k).1 0 1 ≠ 0)
    (c : IntegralCharge) : ChargedIdealTetrahedron where
  vertex j := (g j).1 *ᵥ ![0, 1]
  vertex_ne := by
    intro j k hjk h
    refine hg hjk ?_
    have hd : (g j).1 0 0 * (g j).1 1 1 - (g j).1 0 1 * (g j).1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact (g j).2
    have hk : (g k).1 = (g j).1 * ((g j)⁻¹ * g k).1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    change BlochGroup.det2 ((g j).1 *ᵥ ![0, 1]) ((g k).1 *ᵥ ![0, 1]) = 0 at h
    rw [hk, ← Matrix.mulVec_mulVec] at h
    simp only [BlochGroup.det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_one, zero_add] at h
    linear_combination -h - ((g j)⁻¹ * g k).1 0 1 * hd
  charge := c

end ChargedIdealTetrahedron

/-- The faces `T k` of a D-decorated 4-simplex (a full `B`-cocycle `z` on `Fin 5`), charged as a 2-3
transit with two-tetrahedron side `{i, j}`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def DTetrahedron.IsTransit (i j : Fin 5) (T : Fin 5 → DTetrahedron) : Prop :=
  (∃ z : Fin 5 → Fin 5 → SL(2, ℂ), (∀ a b c, z a b * z b c = z a c) ∧
    ∀ k l m, (T k).cocycle l m = z (k.succAbove l) (k.succAbove m)) ∧
    IntegralCharge.IsTransit i j fun k => (T k).charge

/-- The idealization of a D-tetrahedron: the ideal tetrahedron with vertices `z 0 j · 0`, charged
alike.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def DTetrahedron.idealize (T : DTetrahedron) : ChargedIdealTetrahedron :=
  .ofSL (T.cocycle 0) (by
    intro j k hjk
    rw [← eq_inv_mul_of_mul_eq (T.cocycle_mul 0 j k)]
    exact T.full j k hjk) T.charge

/-- The relations of `P(D)`: the alternating sums `∑ₖ (-1)ᵏ [T k]` of charged D-transits. Gauge
(vertex) changes of the cocycle and branching changes are not relations: a gauge relation would not descend along `F_b`, since
`B` fixes `∞`, not the point `0` used by `DTetrahedron.idealize`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def DecoratedBlochGroup.transits : AddSubgroup (DTetrahedron →₀ ℤ) :=
  AddSubgroup.closure {x | ∃ i j T, DTetrahedron.IsTransit i j T ∧
    x = ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • single (T k) 1}

/-- Baseilhac–Benedetti's Bloch-like group `P(D)`: the free abelian group on D-tetrahedra modulo
charged D-transits.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
abbrev DecoratedBlochGroup := (DTetrahedron →₀ ℤ) ⧸ DecoratedBlochGroup.transits

/-- The relations of `P(I)`: `[T'] - [T]` for congruent `T, T'`, and charged ideal transits.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def EnrichedBlochGroup.relations : AddSubgroup (ChargedIdealTetrahedron →₀ ℤ) :=
  AddSubgroup.closure ({x | ∃ T T', ChargedIdealTetrahedron.Congruent T T' ∧
    x = single T' 1 - single T 1} ∪ {x | ∃ i j T, ChargedIdealTetrahedron.IsTransit i j T ∧
    x = ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • single (T k) 1})

/-- The enriched Bloch group `P(I)`, built on charged hyperbolic ideal tetrahedra up to congruence.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
abbrev EnrichedBlochGroup := (ChargedIdealTetrahedron →₀ ℤ) ⧸ EnrichedBlochGroup.relations

/-- The idealization map `F_b : P(D) → P(I)`, induced by `DTetrahedron.idealize`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def DecoratedBlochGroup.idealization : DecoratedBlochGroup →+ EnrichedBlochGroup :=
  QuotientAddGroup.map _ _ (mapDomain.addMonoidHom DTetrahedron.idealize) <|
    (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨i, j, T, ⟨⟨z, hz, hT⟩, hc⟩, rfl⟩
    let T' : Fin 5 → ChargedIdealTetrahedron := fun k => .ofSL (fun l => z 0 (k.succAbove l))
      (by
        intro l m hlm
        rw [← eq_inv_mul_of_mul_eq (hz 0 (k.succAbove l) (k.succAbove m)), ← hT]
        exact (T k).full l m hlm) (T k).charge
    have h1 : ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • single (T' k) 1 ∈
        EnrichedBlochGroup.relations :=
      AddSubgroup.subset_closure
        (Or.inr ⟨i, j, T', ⟨⟨fun a => (z 0 a).1 *ᵥ ![0, 1], fun _ _ => rfl⟩, hc⟩, rfl⟩)
    have h2 (k : Fin 5) : single (T k).idealize 1 - single (T' k) 1 ∈
        EnrichedBlochGroup.relations := AddSubgroup.subset_closure (Or.inl ⟨T' k, (T k).idealize,
      ⟨rfl, z (k.succAbove 0) 0, 1, fun l => by
        simp only [Pi.one_apply, Units.val_one, one_smul]
        change ((T k).cocycle 0 l).1 *ᵥ ![0, 1] =
          (z (k.succAbove 0) 0).1 *ᵥ ((z 0 (k.succAbove l)).1 *ᵥ ![0, 1])
        rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, hz, hT]⟩, rfl⟩)
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, map_sum]
    simp only [map_zsmul, mapDomain.addMonoidHom_apply, mapDomain_single]
    have : ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • single (T k).idealize (1 : ℤ) =
        ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • single (T' k) (1 : ℤ) + ∑ k : Fin 5,
          (-1 : ℤ) ^ (k : ℕ) • (single (T k).idealize (1 : ℤ) - single (T' k) 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_sub]; abel
    rw [this]
    exact add_mem h1 (sum_mem fun k _ => zsmul_mem (h2 k) _)

/-- Local edges `(t, j, k)` of a face pairing that are identified by gluing a face containing them.
See more: ohtsuki-problems-invariants, §7.4, p. 485, prose.
Catalogue: qt-def-d-triangulation-of-a-decorated-3-manifold-link-bundle-triple. -/
def TetrahedralGluing.EdgeRel {τ : Type*} (g : TetrahedralGluing τ) (e e' : τ × Fin 4 × Fin 4) :
    Prop :=
  ∃ a, e.2.1 ≠ a ∧ e.2.2 ≠ a ∧ (g.partner (e.1, a)).1 = e'.1 ∧
    e'.2 = (g.vertexMap (e.1, a) e.2.1, g.vertexMap (e.1, a) e.2.2)

open Classical in
/-- A D-triangulation of `(W, L, ρ)`: a branched (`IsOrdered`) face pairing of `n` tetrahedra with a
homeomorphism to `W`, each edge with distinct ends; `W` a 3-manifold (no cone-singular point) and
`L` non-empty; signs `∗ₜ = ±1` orienting the tetrahedra coherently (the orientation of `W`); a full
`B`-cocycle (a D-tetrahedron per tetrahedron, agreeing on glued faces; `ρ` is its gauge class, not a
parameter); a set `H` of increasing local edges `(t, j, k)`, `j < k`, realising `L` and Hamiltonian
(every vertex lies on exactly two edge classes of `H`); and an integral charge summing to `0`
around edges of `H` and to `2` around the other edges, and to an even number along every closed
curve that does not back-track. Such a curve is given by the tetrahedra that it crosses, each
entered by the face `enter i` and left by another face `leave i`; the charge that it picks up there
is that of the edge common to the two faces, which is that of the opposite edge
`{enter i, leave i}`. `H` contains no decreasing local edge: such a class would be realised in `L`
without being counted by the Hamiltonian and charge conditions, so `L` need not be a link.
See more: ohtsuki-problems-invariants, §7.4, p. 485, prose.
Catalogue: qt-def-d-triangulation-of-a-decorated-3-manifold-link-bundle-triple. -/
structure DTriangulation (W : Type*) [TopologicalSpace W] (L : Set W) where
  /-- The number of tetrahedra. -/
  n : ℕ
  /-- The face pairing of the `n` tetrahedra. -/
  gluing : TetrahedralGluing (Fin n)
  /-- The identification of the glued space with `W`. -/
  homeo : gluing.space ≃ₜ W
  isManifold : ∀ p : W, ¬IsConeSingularPoint p
  nonempty : L.Nonempty
  isOrdered : gluing.IsOrdered
  vertex_ne : ∀ t j k, j ≠ k → gluing.vertex t j ≠ gluing.vertex t k
  /-- The sign `∗ₜ = ±1` of each tetrahedron (the orientation). -/
  sign : Fin n → ℤˣ
  sign_partner : ∀ f,
    sign (gluing.partner f).1 = -(Equiv.Perm.sign (gluing.vertexMap f) * sign f.1)
  /-- The D-tetrahedron (`B`-cocycle and charge) on each tetrahedron. -/
  tet : Fin n → DTetrahedron
  cocycle_partner : ∀ f j k, j ≠ f.2 → k ≠ f.2 → (tet (gluing.partner f).1).cocycle
    (gluing.vertexMap f j) (gluing.vertexMap f k) = (tet f.1).cocycle j k
  /-- The local edges realising `L`, all increasing. -/
  H : Set (Fin n × Fin 4 × Fin 4)
  H_lt : ∀ e ∈ H, e.2.1 < e.2.2
  H_saturated : ∀ e e', Relation.EqvGen gluing.EdgeRel e e' → e ∈ H → e' ∈ H
  H_two : ∀ t j, ∃ e₁ ∈ H, ∃ e₂ ∈ H, e₁.2.1 < e₁.2.2 ∧ e₂.2.1 < e₂.2.2 ∧
    ¬Relation.EqvGen gluing.EdgeRel e₁ e₂ ∧ ∀ e ∈ H, e.2.1 < e.2.2 →
      ((gluing.vertex e.1 e.2.1 = gluing.vertex t j ∨ gluing.vertex e.1 e.2.2 = gluing.vertex t j) ↔
        Relation.EqvGen gluing.EdgeRel e e₁ ∨ Relation.EqvGen gluing.EdgeRel e e₂)
  L_eq : L = {p | ∃ e ∈ H, ∃ x : stdSimplex ℝ (Fin 4), (∀ a, a ≠ e.2.1 → a ≠ e.2.2 →
    (x : Fin 4 → ℝ) a = 0) ∧ homeo (Quot.mk _ ⟨e.1, x⟩) = p}
  charge_edge : ∀ e : Fin n × Fin 4 × Fin 4, e.2.1 < e.2.2 →
    ∑ e' ∈ Finset.univ.filter (fun e' => e'.2.1 < e'.2.2 ∧ Relation.EqvGen gluing.EdgeRel e e'),
      (tet e'.1).charge.toFun e'.2.1 e'.2.2 = if e ∈ H then 0 else 2
  charge_even : ∀ (m : ℕ) [NeZero m] (t : Fin m → Fin n) (enter leave : Fin m → Fin 4),
    (∀ i, enter i ≠ leave i ∧ gluing.partner (t i, leave i) = (t (i + 1), enter (i + 1))) →
      Even (∑ i, (tet (t i)).charge.toFun (enter i) (leave i))

namespace DTriangulation

variable {W : Type*} [TopologicalSpace W] {L : Set W}

/-- The D-scissors congruence class `c_D = ∑ₜ ∗ₜ [Δₜ] ∈ P(D)` of a D-triangulation.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-d-and-i-scissors-congruence-classes-of-w-l. -/
def dClass (D : DTriangulation W L) : DecoratedBlochGroup :=
  QuotientAddGroup.mk (∑ t, (D.sign t : ℤ) • single (D.tet t) 1)

/-- The I-scissors congruence class `c_I = F_b(c_D) ∈ P(I)`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-d-and-i-scissors-congruence-classes-of-w-l. -/
def iClass (D : DTriangulation W L) : EnrichedBlochGroup :=
  DecoratedBlochGroup.idealization D.dClass

end DTriangulation

namespace ChargedIdealTetrahedron

/-- The modulus of a branched ideal tetrahedron, the cross-ratio of its vertices normalised by
`(∞, 0, 1, w) ↦ w`.
See more: ohtsuki-problems-invariants, §7.4, p. 488, prose.
Catalogue: qt-con-bloch-like-group-p-d-and-enriched-bloch-group-p-i. -/
def modulus (T : ChargedIdealTetrahedron) : ℂ :=
  BlochGroup.crossRatio (T.vertex 0) (T.vertex 1) (T.vertex 2) (T.vertex 3)

end ChargedIdealTetrahedron

namespace DTriangulation

variable {W : Type*} [TopologicalSpace W] {L : Set W}

/-- The flat `B`-bundle of `D` is trivial: its cocycle is a `B`-coboundary `g(v) g(w)⁻¹` of a
function `g` on the vertices.
See more: ohtsuki-problems-invariants, §7.4, p. 485, prose.
Catalogue: qt-def-kashaev-invariant-2. -/
def IsTrivialBundle (D : DTriangulation W L) : Prop :=
  ∃ g : W → SL(2, ℂ), (∀ p, (g p).1 1 0 = 0) ∧ ∀ t j k, (D.tet t).cocycle j k =
    g (D.homeo (D.gluing.vertex t j)) * (g (D.homeo (D.gluing.vertex t k)))⁻¹

end DTriangulation

/-- `ev_n(f)`: the leading Laurent coefficient of a meromorphic `f` at `q_n = exp(2πi/n)`.
See more: costantino-6j-hyperbolic-volume, p. 3, prose (Notation).
Catalogue: qt-def-evaluation-of-a-meromorphic-function-at-a-point-leading-laur. -/
def Complex.evalAtRootOfUnity (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  meromorphicTrailingCoeffAt f (expPrimitiveRoot n)

/-- Gukov's `l(a) = exp(-H'(a))`, `H(a) = lim log J_N(K, e^{2πi/k}) / k` as `N, k → ∞`, `N/k → a`,
for the colored Jones family `J N q = J_N(K, q)`, in the branch-free form
`l(a) = lim J_N(q) / J_{N+1}(q)`, `q = e^{2πi/k}`, along the same limit: `H'(a)` is the limit of the
difference quotients `(log J_{N+1} - log J_N) / k / (1 / k)`, whose exponential needs no branch of
`log`. Real `a`.
See more: gukov-a-polynomial, Eq. (5.29).
Catalogue: qt-def-the-function-l-a-built-from-the-colored-jones-polynomial-asy. -/
def ColoredJones.longitudeFunction (J : ℕ → ℂ → ℂ) (a : ℝ) : ℂ :=
  limUnder (comap (fun p : ℕ × ℕ => (p.1 : ℝ) / p.2) (𝓝 a) ⊓ atTop)
    fun p : ℕ × ℕ => J p.1 (expPrimitiveRoot p.2) / J (p.1 + 1) (expPrimitiveRoot p.2)

open LaurentPolynomial in
/-- Gukov's `l(a)` of the framed link `K` in `ℝ³` (a knot in the source) with its standard
orientation `o` and framing numbers `fr`: `ColoredJones.longitudeFunction` of the normalised
colored Jones family `J'_N(q) = J_{K,N} / [N]`, with Gukov's normalisation `J'_N(unknot) = 1`.
Here `J_{K,N} = FramedLink.coloredJonesUniform K o fr N` (colour `N` = dimension), `[N]` is the
balanced integer `balancedInt A² N`, and the family is evaluated at `q = A⁻⁴` (Gukov's `q` is
Jones's `t`, Kauffman's dictionary), `A = e^{-(log q)/4}` (at `q = e^{2πi/k}`, `k ≥ 2`:
`A = e^{-2πi/4k}`). This is the dictionary of the framing correction `(-A³)^{-fr}` of
`FramedLink.coloredJones` (a positive curl contributes `-A³`), and the reading of
`Canon.Topology.Knot.VolumeConjecture.MelvinMorton` and
`Canon.Topology.Knot.ColoredJones.Normalized`; `q = A⁴` would give the `l(a)` of the mirror knot,
the complex conjugate. The quotient is one of Laurent polynomials: its value at `A` is the limit
of `J_{K,N}(e^w) / [N](e^w)` as `w → -(log q)/4`, `w ≠ -(log q)/4`,
which is `J'_N(A)` whenever `[N] ∣ J_{K,N}` (the case of a knot), also where `q^N = 1` and
`[N](A) = 0`; the quotient of the two values would be `0 / 0` there (at `N = k`, on the way to
`a = 1`). Stated for framed links, like `FramedLink.coloredJones`; for a knot it is the
source's `l(a)`. Real `a`, in the ratio-limit form of `ColoredJones.longitudeFunction`.
See more: gukov-a-polynomial, Eq. (5.29).
See more: gukov-a-polynomial, Eq. (6.1).
Catalogue: qt-def-the-function-l-a-built-from-the-colored-jones-polynomial-asy. -/
def FramedLink.longitudeFunction (K : FramedLink (ℝ × ℝ × ℝ))
    (o : {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
        // euclideanChart ∈ SkeinCube.orientedCharts o})
    (fr : {fr : K.ι → ℤ // ∀ k, K.IsFramingNumber k (fr k)}) (a : ℝ) : ℂ :=
  ColoredJones.longitudeFunction (fun N q => limUnder (𝓝[≠] (-log q / 4)) fun w =>
    eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w)) (K.coloredJonesUniform o fr N) /
      eval₂ (Int.castRingHom ℂ) (Units.mk0 (exp w) (exp_ne_zero w))
        (balancedInt (isUnit_T 2 : IsUnit (T 2 : ℤ[T;T⁻¹])).unit N)) a
