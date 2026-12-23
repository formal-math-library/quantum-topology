/-
The trace homomorphism on the skein algebra of graphs in a space.
-/
import Canon.Lemmas.CharacterVariety.SLnUniversalTrace
import Canon.Lemmas.Skein.GraphResolution.Generation
import Canon.Lemmas.Skein.SLnWeb.WebTrace

/-!
# The trace of graphs in a space

Let `X` be a path connected space with base point `x₀`, and let `A` be a commutative algebra over a
commutative ring `R`.  A graph in `X` whose vertices are `n`-valent sources and sinks has a trace at
every representation of `π₁(X, x₀)` in `SL_n(A)`: the contraction of the matrices of its edges with
the alternating tensors at its vertices, times the traces of its circles
(`Skein.GraphRep.webTrace`).  The trace depends neither on the paths from the base point nor on the
graph within its class, it is multiplicative on disjoint unions, and it satisfies the skein
relations.  It is thus a homomorphism on the skein algebra `A_n(X)` of graphs in `X`.  At the
universal representation its values are the invariant elements of the universal ring.

## Main definition

* `Published.Skein.universalSkeinTrace`: the homomorphism `θ` from the skein algebra of graphs to
  the universal `SL_n`-character ring of the fundamental group.

`Published.Skein.skeinTrace` gives the traces at the representations over any algebra `A`.
-/

universe u v w

open scoped MatrixGroups

noncomputable section

namespace Published.Skein

open _root_.Skein SikoraGraph SLnWeb

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {n : ℕ}
  {A : Type w} [CommRing A]

/-- Paths from the base point to the vertices and to the circles of a graph in a path connected
space. -/
def basePaths (x₀ : X) (D : GraphRep X n) : D.BasePaths x₀ :=
  ⟨fun _ => PathConnectedSpace.somePath _ _, fun _ => PathConnectedSpace.somePath _ _⟩

/-- The homotopy class of a path from the base point to a given point. -/
def pathClass (x₀ x : X) : Path.Homotopic.Quotient x₀ x :=
  .mk (PathConnectedSpace.somePath x₀ x)

/-- Two isomorphic graphs in `X` with homotopic maps have the same trace at every representation,
whatever the paths from the base point. -/
theorem webTrace_eq_webTrace {D D' : GraphRep X n}
    (h : ∃ φ : Iso D.graph D'.graph, (D'.map.comp φ.realize).Homotopic D.map) (α : D.BasePaths x₀)
    (β : D'.BasePaths x₀) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) :
    D.webTrace α ρ = D'.webTrace β ρ := by
  obtain ⟨φ, hφ⟩ := h
  rw [webTrace_eq_evalMap (pathClass x₀), webTrace_eq_evalMap (pathClass x₀),
    ← evalMap_comp_realize _ φ D.isGn D'.isGn, evalMap_eq_of_homotopic _ D.isGn hφ]

/-- The trace at a representation `ρ` of `π₁(X, x₀)` of a graph in `X`, up to isomorphism and
homotopy. -/
def graphTrace (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) : GraphIn X n → A :=
  Quot.lift (fun D => D.webTrace (basePaths x₀ D) ρ) fun _ _ h => webTrace_eq_webTrace h _ _ _

/-- The trace of a graph in `X` is an evaluation of its map, for the chosen paths. -/
theorem exists_graphTrace_eq (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) :
    ∃ σ : FundamentalGroup.Concat X x₀ →* SL(n, A), ∀ D : GraphRep X n,
      graphTrace ρ (Quot.mk _ D) = evalMap (pathClass x₀) D.graph D.map σ :=
  ⟨_, fun _ => webTrace_eq_evalMap _ _ _ _⟩

/-- The trace at a representation `ρ` of `π₁(X, x₀)`, extended to the algebra of graphs in `X`. -/
def graphAlgebraTrace (R : Type v) [CommRing R] [Algebra R A]
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) : GraphAlgebra X R n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨MvPolynomial.aeval (graphTrace ρ), by
    obtain ⟨σ, hσ⟩ := exists_graphTrace_eq ρ
    have hX (D : GraphRep X n) : MvPolynomial.aeval (graphTrace ρ)
        (.X (Quot.mk _ D) : MvPolynomial (GraphIn X n) R) =
          evalMap (pathClass x₀) D.graph D.map σ :=
      (MvPolynomial.aeval_X _ _).trans (hσ D)
    rintro _ _ (⟨f, g, h, hu, rfl, rfl⟩ | ⟨h, hV, hE, hL, rfl, rfl⟩)
    · rw [map_mul]
      exact (hX h).trans ((evalMap_union _ hu σ).trans (congrArg₂ _ (hX f) (hX g)).symm)
    · have := Fintype.ofFinite h.graph.L
      rw [map_one]
      exact (hX h).trans ((evalMap_of_isEmpty _ _ hV hE _ σ).trans (Finset.prod_of_isEmpty _))⟩

/-- The trace on the algebra of graphs extends the trace of graphs. -/
theorem graphAlgebraTrace_of (R : Type v) [CommRing R] [Algebra R A]
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) (c : GraphIn X n) :
    graphAlgebraTrace R ρ (GraphAlgebra.of X R n c) = graphTrace ρ c :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MvPolynomial.aeval_X _ _)

/-- The traces of the elements of the skein algebra `A_n(X)` of graphs in a path connected space `X`
at the representations of `π₁(X, x₀)` in `SL_n(A)`: the class of a graph in `X` goes to the function
whose value at `ρ` is the trace of the graph at `ρ`.

See more: sikora-sln-character-varieties-graphs p.10
See more: sikora-sln-character-varieties-graphs p.17 -/
def skeinTrace (R : Type v) [CommRing R] (A : Type w) [CommRing A] [Algebra R A] (n : ℕ) (x₀ : X) :
    GraphSkeinAlgebra X R n →ₐ[R] ((FundamentalGroup.Concat X x₀ →* SL(n, A)) → A) :=
  AlgHom.pi fun ρ => RingQuot.liftAlgHom R ⟨graphAlgebraTrace R ρ, by
    obtain ⟨σ, hσ⟩ := exists_graphTrace_eq ρ
    have hD (D : GraphRep X n) : graphAlgebraTrace R ρ (GraphAlgebra.of X R n (Quot.mk _ D)) =
        evalMap (pathClass x₀) D.graph D.map σ :=
      (graphAlgebraTrace_of R ρ _).trans (hσ D)
    rintro _ _ (⟨F, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · simp only [map_sum, map_zsmul]
      exact (hD _).trans ((evalMap_skeinFamily _ F σ).trans
        (Finset.sum_congr rfl fun τ _ => congrArg _ (hD _).symm))
    · rw [map_natCast]
      exact (hD _).trans (graphValue_loopGraph_one _ x σ)⟩

/-- The value at the class of a graph. -/
theorem skeinTrace_mk {R : Type v} [CommRing R] [Algebra R A] (D : GraphRep X n)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) :
    skeinTrace R A n x₀ (GraphSkeinAlgebra.of X R n (Quot.mk _ D)) ρ =
      D.webTrace (basePaths x₀ D) ρ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (graphAlgebraTrace_of R ρ _)

/-- The value at the loop `L_γ` is the trace of the matrix of `γ`. -/
theorem skeinTrace_loop {R : Type v} [CommRing R] [Algebra R A] (γ : FundamentalGroup.Concat X x₀)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) :
    skeinTrace R A n x₀ (GraphSkeinAlgebra.loop X R n γ) ρ =
      (ρ γ : Matrix (Fin n) (Fin n) A).trace :=
  (skeinTrace_mk _ ρ).trans
    ((webTrace_eq_evalMap (pathClass x₀) _ _ _).trans (graphValue_loopGraph (pathClass x₀) γ ρ))

omit [PathConnectedSpace X] in
/-- The trace of a graph is natural in the ring of coefficients. -/
theorem map_webTrace {B : Type v} [CommRing B] (f : A →+* B) (D : GraphRep X n)
    (α : D.BasePaths x₀) (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) :
    f (D.webTrace α ρ) = D.webTrace α ((Matrix.SpecialLinearGroup.map f).comp ρ) := by
  classical
  have := Fintype.ofFinite D.graph.L
  have := Fintype.ofFinite D.graph.E
  have := Fintype.ofFinite D.graph.V
  have h v g : f (D.graph.vertexTensor A n v g) = D.graph.vertexTensor B n v g := by
    simp only [vertexTensor, map_prod, apply_ite f, map_sum, map_intCast, map_zero, map_one]
    congr!
  simp [GraphRep.webTrace, finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, h, Matrix.trace]

/-- The trace at the universal representation determines the traces at all representations. -/
theorem lift_skeinTrace_universalRep {R : Type v} [CommRing R] [Algebra R A]
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, A)) (a : GraphSkeinAlgebra X R n) :
    SLRepRing.lift ρ (skeinTrace R _ n x₀ a (universalRep R n _)) = skeinTrace R A n x₀ a ρ := by
  have hρ : (Matrix.SpecialLinearGroup.map (SLRepRing.lift (R := R) ρ).toRingHom).comp
      (universalRep R n _) = ρ :=
    MonoidHom.ext fun g => Subtype.ext (Matrix.ext fun i j =>
      SLRepRing.lift_entry_universalRep ρ g i j)
  have h : (SLRepRing.lift ρ).comp
      ((Pi.evalAlgHom R _ (universalRep R n _)).comp (skeinTrace R _ n x₀)) =
      (Pi.evalAlgHom R _ ρ).comp (skeinTrace R A n x₀) := by
    refine AlgHom.ext_of_adjoin_eq_top adjoin_range_graphSkeinAlgebra_of ?_
    rintro _ ⟨⟨D⟩, rfl⟩
    exact (congrArg (SLRepRing.lift ρ) (skeinTrace_mk D _)).trans
      ((map_webTrace (SLRepRing.lift ρ).toRingHom D _ _).trans
        ((congrArg _ hρ).trans (skeinTrace_mk D ρ).symm))
  exact DFunLike.congr_fun h a

/-- If the traces of the matrices of a representation over the universal ring are invariant, then
so are the traces of all elements of the skein algebra at it. -/
theorem skeinTrace_mem_characterRing {R : Type v} [CommRing R]
    (ρ : FundamentalGroup.Concat X x₀ →* SL(n, SLRepRing R n (FundamentalGroup.Concat X x₀)))
    (h : ∀ γ, (ρ γ).1.trace ∈ characterRing R n (FundamentalGroup.Concat X x₀))
    (a : GraphSkeinAlgebra X R n) :
    skeinTrace R (SLRepRing R n (FundamentalGroup.Concat X x₀)) n x₀ a ρ ∈
      characterRing R n (FundamentalGroup.Concat X x₀) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
      (skeinTrace R (SLRepRing R 0 (FundamentalGroup.Concat X x₀)) 0 x₀ a ρ)
    obtain ⟨r, rfl⟩ :=
      MvPolynomial.C_surjective (FundamentalGroup.Concat X x₀ × Fin 0 × Fin 0) p
    rw [← hp]
    exact (characterRing R 0 (FundamentalGroup.Concat X x₀)).algebraMap_mem r
  · have key : (⊤ : Subalgebra R (GraphSkeinAlgebra X R n)) ≤
        (characterRing R n (FundamentalGroup.Concat X x₀)).comap
          ((Pi.evalAlgHom R _ ρ).comp (skeinTrace R _ n x₀)) := by
      rw [← GraphSkeinAlgebra.adjoin_range_loopGraph_eq_top X n x₀ R hn, Algebra.adjoin_le_iff]
      rintro _ ⟨γ, rfl⟩
      exact (congrArg (· ∈ characterRing R n _) (skeinTrace_loop γ ρ)).mpr (h γ)
    exact key Algebra.mem_top

/-- The *trace homomorphism* `θ : A_n(X) → Rep_n(G)^{GL_n(R)}` from the skein algebra of graphs in a
path connected space `X` to the universal `SL_n`-character ring of its fundamental group
`G = π₁(X, x₀)`: the class of a graph in `X` goes to its trace at the universal representation
`j : G → SL_n(Rep_n(G))`.  It takes a loop `L_γ` to `tr (j γ)`, and for `n > 0` it is determined by
this.

See more: sikora-sln-character-varieties-graphs p.10
See more: sikora-sln-character-varieties-graphs p.17
Convention: `n` is any natural number, where the source takes it positive. -/
def universalSkeinTrace (R : Type v) [CommRing R] (n : ℕ) (x₀ : X) :
    GraphSkeinAlgebra X R n →ₐ[R] characterRing R n (FundamentalGroup.Concat X x₀) :=
  AlgHom.codRestrict ((Pi.evalAlgHom R _ (universalRep R n _)).comp (skeinTrace R _ n x₀)) _
    (skeinTrace_mem_characterRing _ fun γ => trace_universalRep_mem_characterRing γ)

end Published.Skein
