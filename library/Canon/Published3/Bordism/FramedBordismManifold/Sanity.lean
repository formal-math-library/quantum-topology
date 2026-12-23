/-
Tests of the framed manifold of a framed bordism.
-/
import Canon.Bordism.Higher.ChiralValue
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.PointPieces
import Canon.Published3.Bordism.FramedBordismManifold

/-!
# Tests of the framed manifold of a framed bordism

The framed point gives an open cube with its standard framing, and a closed framed manifold, as a
bordism from the empty set to itself, gives this manifold.  Without its framing the manifold is that
of the underlying bordism.  A framed bordism is determined by its intervals and its framed manifold,
and its pieces are the parts of this manifold.
-/

namespace Published3.FramedBordismManifoldSanity

open CategoryTheory Opposite Simplicial HigherBord
open FactorizationHomology (FramedManifold FrGraph Inf toInf)
open scoped Manifold ContDiff

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- The manifold of the framed point is the open unit cube with the standard framing of `ℝ^n`. -/
theorem mem_graph_point (g : Inf n × Inf n × (Fin n → ℝ)) :
    g ∈ (framedBordismManifold (K := fun _ => ⦋0⦌) (PBordFrGamma.point n)).graph ↔
      g ∈ FrGraph.lin 1 ∧ ∀ i, 0 < g.1.2 i ∧ g.1.2 i < 1 := by
  refine Iff.trans ?_ ((PBordFrGamma.mem_pieceGraph_point Set.univ g).trans
    (and_congr_right' (and_iff_right trivial)))
  exact exists_congr fun z => and_congr_right' (and_iff_right trivial).symm

/-- The pieces of a framed bordism are the parts of its manifold. -/
theorem pieceManifold_eq_restrict (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {B : Set (Fin n → ℝ)} (hB : IsOpen B) :
    PBordFrGamma.pieceManifold x hB =
      (framedBordismManifold x).restrict {y | y.2 ∈ B} (hB.preimage continuous_snd) := by
  refine FramedManifold.ext (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨z, hz, hB, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hB⟩
  · rintro ⟨⟨z, hz, rfl⟩, hB⟩
    exact ⟨z, hz, hB, rfl⟩

/-- Without the framing it is the manifold of the underlying bordism. -/
theorem mem_support_iff (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (y : Inf n) :
    y ∈ (framedBordismManifold x).support ↔ (y.1, y.2, ExtSimplex.vertex 0) ∈
      ((((PBordFrGamma.forget n n).app (1 : ℕ)).app (op K)).app (op ⦋0⦌) x).1.2 0 := by
  constructor
  · rintro ⟨u, v, z, hz, hg⟩
    cases hg
    exact ⟨z, hz, Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _))⟩
  · rintro ⟨z, hz, hy⟩
    have h1 : z.1.1 = (y.1, y.2, ExtSimplex.vertex 0) := hy
    exact ⟨_, _, z, hz, by rw [h1]⟩

/-- A framed bordism is determined by its intervals and its manifold. -/
theorem eq_of_framedBordismManifold_eq
    {x x' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} (hI : x.1.1 = x'.1.1)
    (h : framedBordismManifold x = framedBordismManifold x') : x = x' := by
  have key : ∀ {x x' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌},
      framedBordismManifold x = framedBordismManifold x' → x.1.2 0 ⊆ x'.1.2 0 := by
    intro x x' h z hz
    obtain ⟨z', hz', hg⟩ := (congrArg FramedManifold.graph h).subset ⟨z, hz, rfl⟩
    obtain ⟨⟨⟨a, t, s⟩, u⟩, ⟨e, v⟩⟩ := z
    obtain ⟨⟨⟨a', t', s'⟩, u'⟩, ⟨e', v'⟩⟩ := z'
    simp only [Prod.mk.injEq] at hg
    obtain ⟨⟨rfl, rfl⟩, rfl, hv⟩ := hg
    obtain rfl : s = s' := (ExtSimplex.eq_vertex_zero s).trans (ExtSimplex.eq_vertex_zero s').symm
    obtain rfl : v = v' := WithLp.ofLp_injective 2 hv
    exact hz'
  refine Subtype.ext (Prod.ext hI (funext fun i => ?_))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (key h).antisymm (key h.symm)

/-- The manifold of a closed manifold `M` with a framing `F`, as a framed bordism, is `M` embedded
by a map `j`; a tangent vector has the coordinates `v` if it is the image of `F v`. -/
theorem exists_graph_eq [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
    {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌}
    (h : PBordFrGamma.IsClosedFramedManifold p M F) :
    ∃ (r : ℕ) (j : M → (Fin r → ℝ) × (Fin n → ℝ)),
      ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
        (framedBordismManifold p).graph = Set.range fun q : M × EuclideanSpace ℝ (Fin n) =>
          (toInf r n (j q.1), toInf r n
            (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j q.1 (F q.1 q.2)),
              WithLp.ofLp q.2) := by
  obtain ⟨r, j, hj, hinj, -, -, hp⟩ := h.exists_familyGraph
  refine ⟨r, j, hj, hinj, Set.ext fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    rw [hp] at hz
    obtain ⟨⟨⟨t, x⟩, v⟩, rfl⟩ := hz
    exact ⟨(x, v), rfl⟩
  · rintro ⟨⟨x, v⟩, rfl⟩
    exact ⟨_, hp.symm.subset ⟨((0, x), v), rfl⟩, rfl⟩

end Published3.FramedBordismManifoldSanity
