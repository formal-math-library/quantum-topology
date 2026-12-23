import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.TQFT.FiniteGauge.Prism

/-!
# Straight prisms over singular chains

The prism of height `h` over a chain of a space `X` is a chain of `X × ℝ` made of straight
simplices over each simplex. Its boundary is the chain at height `h` minus the one at height zero
minus the prism over the boundary.
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {n k : ℕ}

/-- The simplex of `X × ℝ` that is straight over the singular simplex `τ`, with given vertices. -/
def prismSimplex (τ : SingularSimplex X n) (v : Fin (k + 1) → ClosedSimplex n × ℝ) :
    SingularSimplex (X × ℝ) k :=
  (τ.comp (affineSimplex (Prod.fst ∘ v))).prodMk (straightSimplex (Prod.snd ∘ v))

theorem face_prismSimplex (τ : SingularSimplex X n) (v : Fin (k + 2) → ClosedSimplex n × ℝ)
    (i : Fin (k + 2)) :
    (prismSimplex τ v).face i = prismSimplex τ (v ∘ i.succAbove) := by
  refine ContinuousMap.ext fun t ↦ Prod.ext ?_ ?_
  · exact congrArg τ (DFunLike.congr_fun (affineSimplex_face (Prod.fst ∘ v) i) t)
  · exact (straightSimplex_comp (Prod.snd ∘ v) i.succAbove t).symm

theorem prismSimplex_map (τ : SingularSimplex X (n + 1)) (j : Fin (n + 2))
    (v : Fin (k + 1) → ClosedSimplex n × ℝ) :
    prismSimplex (τ.face j) v =
      prismSimplex τ (fun i ↦ (stdSimplex.map j.succAbove (v i).1, (v i).2)) := by
  refine ContinuousMap.ext fun t ↦ Prod.ext (congrArg τ ?_) rfl
  show stdSimplex.map j.succAbove (affineSimplex (Prod.fst ∘ v) t) = _
  rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
  congr 2
  funext i
  exact (map_eq_affineSimplex _ _).symm

/-- The vertices of the standard simplex at height `h`. -/
def levelVertices (h : ℝ) (n : ℕ) : Fin (n + 1) → ClosedSimplex n × ℝ :=
  fun i ↦ (simplexVertex i, h)

theorem prismSimplex_levelVertices (τ : SingularSimplex X n) (h : ℝ) :
    prismSimplex τ (levelVertices h n) = τ.prodMk (ContinuousMap.const _ h) := by
  refine ContinuousMap.ext fun t ↦ Prod.ext (congrArg τ (affineSimplex_simplexVertex t)) ?_
  show ∑ i, t i • h = h
  rw [← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul]

variable (X) in
/-- The prism of height `h` over chains. -/
def prismChain (h : ℝ) (n : ℕ) : singularChains X n →+ singularChains (X × ℝ) (n + 1) :=
  evalChain fun τ ↦ FiniteGauge.prismSum (fun v ↦ (prismSimplex τ v).toChain)
    (levelVertices 0 n) (levelVertices h n)

theorem prismChain_toChain (h : ℝ) (τ : SingularSimplex X n) :
    prismChain X h n τ.toChain = FiniteGauge.prismSum (fun v ↦ (prismSimplex τ v).toChain)
      (levelVertices 0 n) (levelVertices h n) :=
  evalChain_toChain _ τ

theorem singularBoundary_prismSimplex (τ : SingularSimplex X n)
    (v : Fin (k + 2) → ClosedSimplex n × ℝ) :
    singularBoundary (X × ℝ) k (prismSimplex τ v).toChain =
      FiniteGauge.tupleCoboundary (fun w ↦ (prismSimplex τ w).toChain) v := by
  simp only [singularBoundary_toChain, face_prismSimplex, FiniteGauge.tupleCoboundary]

/-- The boundary of a prism. -/
theorem singularBoundary_prismChain (h : ℝ) (c : singularChains X (n + 1)) :
    singularBoundary (X × ℝ) (n + 1) (prismChain X h (n + 1) c) =
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) (n + 1) c -
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))) (n + 1) c -
      prismChain X h n (singularBoundary X n c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary (X × ℝ) (n + 1)).comp (prismChain X h (n + 1)))
    (g := pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) (n + 1) -
      pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))) (n + 1) -
      (prismChain X h n).comp (singularBoundary X n)) fun τ ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, prismChain_toChain,
    FiniteGauge.prismSum, map_sum, map_zsmul, singularBoundary_prismSimplex]
  refine (FiniteGauge.prismSum_tupleCoboundary _ _ _).trans ?_
  simp only [pushChain_toChain, prismSimplex_levelVertices, singularBoundary_toChain, map_sum,
    map_zsmul, prismChain_toChain, FiniteGauge.prismSum]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine congrArg₂ (· • ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [prismSimplex_map]
  refine congrArg (fun w ↦ ((-1 : ℤ) ^ (i : ℕ)) • (prismSimplex τ w).toChain) (funext fun l ↦ ?_)
  simp only [FiniteGauge.prismVertices]
  split_ifs <;>
    simp [levelVertices, simplexVertex]

/-- The prism over a chain lying in `A` lies over `A`. -/
theorem prismChain_mem_chainsWithin (h : ℝ) {A : Set X} {c : singularChains X n}
    (hc : c ∈ chainsWithin A n) : prismChain X h n c ∈ chainsWithin (A ×ˢ univ) (n + 1) := by
  refine map_mem_of_mem_chainsOf _ (fun τ hτ ↦ ?_) hc
  rw [prismChain_toChain]
  refine sum_mem fun i _ ↦ zsmul_mem (toChain_mem_chainsOf ?_) _
  rintro _ ⟨t, rfl⟩
  exact ⟨hτ ⟨_, rfl⟩, mem_univ _⟩

end Canon

end
