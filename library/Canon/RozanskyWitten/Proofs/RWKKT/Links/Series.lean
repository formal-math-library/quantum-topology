/-
The series of configuration integrals of curves in three-space for a two-form on pairs.
-/
import Canon.Jacobi.KnotSeries
import Canon.Jacobi.TangleSpace

/-!
# The link series for a two-form on pairs

Let `γ i`, `i : Fin m`, be curves of period `2π` in `ℝ³`, and `η` a two-form on pairs of points
of `ℝ³`, for instance a propagator of the three-sphere read off the point at infinity.  A
uni-trivalent graph with legs `L`, the leg `l` on the curve `site l` in the cyclic order of the
lists `order i`, has as integral that of the product of the pull-backs of `η` by the pairs of
ends of its edges, over the configurations of distinct points.  The orientation is that of
`Jacobi.Diagram.knotConfigurationIntegral`: the coordinates stand for the half-edges, which are
listed edge by edge, tail before head.

The series is the sum over the named graphs with `c i` legs on the `i`-th circle, those of one
circle in their natural cyclic order, each divided by the `t! 6^t ∏ max 1 (c i)` namings.

## Main definitions

* `Links.IsCurveSystem`: the curves of a link.
* `Links.roundForm`: the pull-back of the normalised area form by the direction.
* `Links.formValue`, `Links.density`, `Links.configurations`, `Links.integral`.
* `Links.diagramClass`, `Links.term`.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace ConjectureProofs.RWKKT.Links

open Jacobi Jacobi.Diagram

/-- Three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A two-form on the pairs of points of three-space. -/
abbrev PairForm : Type :=
  Space × Space → (Space × Space) [⋀^Fin 2]→L[ℝ] ℝ

/-- The curves of a link: smooth, of period `2π`, immersed, embedded and disjoint. -/
structure IsCurveSystem {m : ℕ} (γ : Fin m → ℝ → Space) : Prop where
  /-- The curves are smooth. -/
  smooth : ∀ i, ContDiff ℝ ∞ (γ i)
  /-- They have period `2π`. -/
  periodic : ∀ i, Function.Periodic (γ i) (2 * Real.pi)
  /-- Their velocities do not vanish. -/
  immersion : ∀ i θ, deriv (γ i) θ ≠ 0
  /-- They meet neither themselves nor each other. -/
  embedded : ∀ i j θ θ', γ i θ = γ j θ' → i = j ∧ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi)

/-- The pull-back of the normalised area form by the direction from the first point to the
second. -/
def roundForm : PairForm := fun p =>
  (Manifold.solidAngleForm (p.2 - p.1)).compContinuousLinearMap
    (ContinuousLinearMap.snd ℝ Space Space - ContinuousLinearMap.fst ℝ Space Space)

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] {m : ℕ}

/-- One half of every edge: that with the smaller number in some listing of the half-edges. -/
def someTails (D : Diagram V L) : Finset (HalfEdge V L) :=
  Finset.univ.filter fun h => Fintype.equivFin _ h < Fintype.equivFin _ (D.pair h)

omit [DecidableEq V] [DecidableEq L] in
/-- The chosen tails contain one half of every edge. -/
theorem isEdgeDirection_someTails (D : Diagram V L) : D.IsEdgeDirection (someTails D) := by
  intro h
  simp only [someTails, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair, not_lt]
  exact ⟨le_of_lt, fun hle => hle.lt_of_ne fun he =>
    D.pair_ne h ((Fintype.equivFin _).injective he).symm⟩

/-- The value at the positions `p`, on the vectors `w` listed by the half-edges edge by edge, of
the product over the edges of the pull-backs of the forms `η h` by the pairs of ends. -/
def formValue (D : Diagram V L) (T : Finset (HalfEdge V L)) (η : HalfEdge V L → PairForm)
    (p : V ⊕ L → Space) (w : HalfEdge V L → V ⊕ L → Space) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * ∑ σ : Equiv.Perm (HalfEdge V L),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T,
      η h (p (vertexOf h), p (vertexOf (D.pair h)))
        ![(w (σ h) (vertexOf h), w (σ h) (vertexOf (D.pair h))),
          (w (σ (D.pair h)) (vertexOf h), w (σ (D.pair h)) (vertexOf (D.pair h)))]

/-- The points of the vertices in the configuration `(u, y)`. -/
def position (γ : Fin m → ℝ → Space) (site : L → Fin m) (c : (L → ℝ) × (V → Space)) :
    V ⊕ L → Space :=
  Sum.elim c.2 fun l => γ (site l) (c.1 l)

/-- The coordinate vector of a half-edge as velocities of the vertices. -/
def velocity (γ : Fin m → ℝ → Space) (site : L → Fin m) (c : (L → ℝ) × (V → Space)) :
    HalfEdge V L → V ⊕ L → Space :=
  Sum.elim (fun a => Pi.single (Sum.inl a.1) (EuclideanSpace.single a.2 1))
    fun l => Pi.single (Sum.inr l) (deriv (γ (site l)) (c.1 l))

/-- The configurations: parameters of the legs in `[0, 2π)`, on each circle in the cyclic order
of its list, and points of the trivalent vertices, all the points being distinct. -/
def configurations (γ : Fin m → ℝ → Space) (site : L → Fin m) (order : Fin m → List L) :
    Set ((L → ℝ) × (V → Space)) :=
  {c | (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧
    (∀ i, ∃ r : List L, r.IsRotated (order i) ∧ r.Pairwise fun a b => c.1 a < c.1 b) ∧
    Function.Injective (position γ site c)}

/-- The pulled back form of top degree in the coordinates `(u, y)`, one form for each tail. -/
def density (D : Diagram V L) (T : Finset (HalfEdge V L)) (η : HalfEdge V L → PairForm)
    (γ : Fin m → ℝ → Space) (site : L → Fin m) (c : (L → ℝ) × (V → Space)) : ℝ :=
  formValue D T η (position γ site c) (velocity γ site c)

/-- The legs of `c i` named slots on each circle, in their natural order. -/
def circleLegs (c : Fin m → ℕ) (i : Fin m) : List (Σ i, Fin (c i)) :=
  (List.finRange (c i)).map (Sigma.mk i)

/-- The configuration integral of a named graph on curves for one two-form at every edge; zero
where it does not converge absolutely. -/
def integral {t : ℕ} {c : Fin m → ℕ} (D : Diagram (Fin t) (Σ i, Fin (c i))) (η : PairForm)
    (γ : Fin m → ℝ → Space) : ℝ :=
  ∫ x in configurations γ Sigma.fst (circleLegs c),
    density D (someTails D) (fun _ => η) γ Sigma.fst x

/-- The integrals of the named graphs without loop converge absolutely. -/
def IsIntegrable (η : PairForm) (γ : Fin m → ℝ → Space) : Prop :=
  ∀ (t : ℕ) (c : Fin m → ℕ) (D : Diagram (Fin t) (Σ i, Fin (c i))), D.IsLoopFree →
    IntegrableOn (density D (someTails D) (fun _ => η) γ Sigma.fst)
      (configurations γ Sigma.fst (circleLegs c))

/-! ### The series -/

variable (k : Type*) [Field k] [CharZero k]

/-- A named graph with a leg in every component as a diagram on `m` circles. -/
def toTangleDiagram {t : ℕ} {c : Fin m → ℕ} (D : Diagram (Fin t) (Σ i, Fin (c i)))
    (h : D.IsLegLinked) : TangleDiagram (Fin m) where
  V := Fin t
  L := Σ i, Fin (c i)
  graph := D
  legs := circleLegs c
  legs_nodup i := (List.nodup_finRange _).map sigma_mk_injective
  legs_disjoint i j hij := by
    intro a ha hb
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', -, hb'⟩ := List.mem_map.1 hb
    exact hij (congrArg Sigma.fst hb').symm
  legs_cover l := ⟨l.1, List.mem_map.2 ⟨l.2, List.mem_finRange _, rfl⟩⟩
  linked_leg := h

open Classical in
/-- The class of a named graph on `m` circles, zero if some component has no leg. -/
def diagramClass {t : ℕ} {c : Fin m → ℕ} (D : Diagram (Fin t) (Σ i, Fin (c i))) :
    TangleSpace k (fun _ : Fin m => SiteKind.circle) :=
  if h : D.IsLegLinked then TangleSpace.of k _ (toTangleDiagram D h) else 0

/-- The number of namings of a diagram with `t` trivalent vertices and `c i` legs on the
`i`-th circle. -/
def namingCount (t : ℕ) (c : Fin m → ℕ) : ℕ :=
  t.factorial * 6 ^ t * ∏ i, max 1 (c i)

/-- The numbers of legs on the circles that leave room in degree `n`. -/
def legCounts (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (2 * n + 1)).filter fun c => ∑ i, c i ≤ 2 * n

/-- The leg counts of degree `n` are those of at most `2 n` legs. -/
theorem mem_legCounts {n : ℕ} {c : Fin m → ℕ} : c ∈ legCounts m n ↔ ∑ i, c i ≤ 2 * n := by
  simp only [legCounts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)).trans h)

omit [CharZero k] in
/-- The class of a named graph has half the number of its vertices as degree. -/
theorem diagramClass_mem_degreePart {t n : ℕ} {c : Fin m → ℕ}
    (D : Diagram (Fin t) (Σ i, Fin (c i))) (hn : t + ∑ i, c i = 2 * n) :
    diagramClass k D ∈ TangleSpace.degreePart k (fun _ : Fin m => SiteKind.circle) n := by
  classical
  rw [diagramClass]
  split_ifs with h
  · refine Submodule.subset_span ⟨toTangleDiagram D h, ?_, rfl⟩
    change (Fintype.card (Fin t) + Fintype.card (Σ i, Fin (c i))) / 2 = n
    rw [Fintype.card_fin, Fintype.card_sigma, Finset.sum_congr rfl fun i _ => Fintype.card_fin _,
      hn]
    omega
  · exact Submodule.zero_mem _

variable [Algebra ℝ k]

/-- The part of degree `n` of the series: integral times class over the named graphs without
loop, divided by the numbers of namings. -/
def term (η : PairForm) (γ : Fin m → ℝ → Space) (n : ℕ) :
    TangleSpace k (fun _ : Fin m => SiteKind.circle) :=
  ∑ c ∈ legCounts m n, (namingCount (2 * n - ∑ i, c i) c : k)⁻¹ •
    ∑ᶠ D ∈ {D : Diagram (Fin (2 * n - ∑ i, c i)) (Σ i, Fin (c i)) | D.IsLoopFree},
      algebraMap ℝ k (integral D η γ) • diagramClass k D

omit [CharZero k] in
/-- The `n`-th term has degree `n`. -/
theorem term_mem_degreePart (η : PairForm) (γ : Fin m → ℝ → Space) (n : ℕ) :
    term k η γ n ∈ TangleSpace.degreePart k (fun _ : Fin m => SiteKind.circle) n := by
  refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ ?_
  refine finsum_mem_induction _ (Submodule.zero_mem _)
    (fun _ _ ha hb => Submodule.add_mem _ ha hb) fun D _ => Submodule.smul_mem _ _ ?_
  refine diagramClass_mem_degreePart k D ?_
  have := mem_legCounts.1 hc
  omega

end ConjectureProofs.RWKKT.Links

end
