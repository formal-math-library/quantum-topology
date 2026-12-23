import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.FlipPath
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.SinkExistence
import Canon.Other.Proofs.QuantumGroup.Cluster.ExchangeType

/-!
# Muller's theorem `A = U` for triangle gluings

The principal matrices at sets of edges of gluings without corner cycles, in which each part has two
walls, form a class to which Muller's criterion applies: flips mutate them, and some flipped matrix
has a sink or source next to an index at either of which one may freeze. So a quantum cluster
algebra with the exchange type of such a gluing equals its upper cluster algebra.
-/

noncomputable section

namespace Canon.TriangleGluing

open QuantumSeed

/-- The principal matrix at a set of interior edges of a gluing without corner cycles in which,
after cutting along all other edges, every part keeps two sides on the boundary. -/
inductive IsSurfaceMatrix : ∀ m : Type, Matrix m m ℤ → Prop
  | of {E F : Type} [Fintype F] (G : TriangleGluing E F) (M : Finset E)
      (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c)
      (hM : (M : Set E) ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls (M : Set E)) :
      IsSurfaceMatrix M (G.principalMatrix M)

/-- Surface matrices satisfy the hypothesis of Muller's criterion. -/
theorem exists_sink_of_isSurfaceMatrix (m : Type) [Fintype m] [DecidableEq m] (A : Matrix m m ℤ)
    (hA : IsSurfaceMatrix m A) (hne : A ≠ 0) :
    ∃ A', Relation.ReflTransGen (fun X Y => ∃ a, Y = mutateForm X a) A A' ∧
      ∃ i j, A' i j ≠ 0 ∧ ((∀ l, 0 ≤ A' l j) ∨ ∀ l, A' l j ≤ 0) ∧
        ∀ d, d = i ∨ d = j → ∃ (n : Type) (A'' : Matrix n n ℤ) (e : n ≃ {x : m // x ≠ d}),
          IsSurfaceMatrix n A'' ∧ ∀ a b, A'' a b = A' (e a) (e b) := by
  cases hA with | @of E F _ G M hc hM h₂ => ?_
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b : M, G.skewAdjacency a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext₂ fun a b => by simp [principalMatrix, h a b])
  obtain ⟨G', x, y, hp, hx, hy, hxy, hsign, hx₂, hy₂, -, hM'⟩ :=
    exists_sink_or_source hc hM h₂ (Finset.mem_coe.2 a.2) (Finset.mem_coe.2 b.2) hab
  obtain ⟨hc', hpath⟩ := hp.principalMatrix_reflTransGen hc
  have hskew : ∀ i j, G'.skewAdjacency j i = -G'.skewAdjacency i j := fun i j => by
    simp [skewAdjacency]
  refine ⟨G'.principalMatrix M, ?_, ⟨x, hx⟩, ⟨y, hy⟩, ?_, ?_, ?_⟩
  · convert hpath
  · simp only [principalMatrix, ← hskew]
    exact hxy
  · refine hsign.imp (fun h l => ?_) (fun h l => ?_) <;> simp only [principalMatrix, ← hskew]
    exacts [h _ (Finset.mem_coe.2 l.2), h _ (Finset.mem_coe.2 l.2)]
  intro d hd
  have hd₂ : G'.HasTwoWalls (↑(M.erase (d : E)) : Set E) := by
    rw [Finset.coe_erase]
    rcases hd with rfl | rfl
    exacts [hx₂, hy₂]
  let e : ↥(M.erase (d : E)) ≃ {l : M // l ≠ d} :=
    { toFun := fun l => ⟨⟨l, Finset.mem_of_mem_erase l.2⟩,
        fun h => Finset.ne_of_mem_erase l.2 (congrArg Subtype.val h)⟩
      invFun := fun l => ⟨l.1, Finset.mem_erase.2 ⟨fun h => l.2 (Subtype.ext h), l.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨_, _, e, .of G' _ hc' (fun l hl => hM' (Finset.mem_of_mem_erase hl)) hd₂, fun _ _ => rfl⟩

/-- A quantum cluster algebra with the exchange type of a gluing without corner cycles, each part
of which has two boundary sides, is equal to its upper cluster algebra. -/
theorem quantumClusterAlgebra_eq_upper_of_gluing {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] (G : TriangleGluing E F) (hc : ∀ c, ¬ Relation.TransGen G.NextCorner c c)
    (h₂ : G.HasTwoWalls G.interiorEdges) {κ : Type} [Fintype κ] [DecidableEq κ] {ex : Finset κ}
    {k : Type*} [CommRing k] {v : kˣ} {D : Type*} [DivisionRing D] [Algebra k D]
    (Q : QuantumSeed v D ex)
    (h : Q.HasExchangeType fun i j : G.interiorEdges => G.clusterExchangeMatrix i j) :
    Q.quantumClusterAlgebra = Q.quantumUpperClusterAlgebra := by
  obtain ⟨Q', e, hQ, he⟩ := h
  refine le_antisymm Q.quantumClusterAlgebra_le_upper ?_
  rw [quantumClusterAlgebra_eq_of_equivalent hQ, quantumUpperClusterAlgebra_eq_of_equivalent hQ]
  exact quantumUpperClusterAlgebra_le_of_mem_class IsSurfaceMatrix
    (fun m => exists_sink_of_isSurfaceMatrix m) Q' e
    (.of G G.interiorEdges hc (fun _ he => by simpa [interiorEdges] using he) h₂) he

end Canon.TriangleGluing
