/-
Bistellar chains give piecewise linearly homeomorphic manifolds.
-/
import Canon.Topology.PiecewiseLinear.Triangulated.Statements
import Canon.Bridge.Proofs.Pachner.SphereLinks
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Lemmas.SimplicialComplex.BistellarPL

/-!
# Pachner's theorem: proofs

* `Pachner.nonempty_plEquiv_of_bistellar_chain_proved`: triangulations joined by bistellar moves
  and isomorphisms give piecewise linearly homeomorphic manifolds.
* `Pachner.exists_bistellar_chain_of_plEquiv_proved`: Pachner's theorem.
-/

open Geometry.SimplicialComplex PreAbstractSimplicialComplex

noncomputable section

namespace Pachner

universe u v w x

section Chains

variable {V : Type u} [DecidableEq V] {W : Type v} [DecidableEq W]

/-- The standard realisation of a complex without faces has no points. -/
theorem space_onFinsupp_eq_empty {κ : Type*} [DecidableEq κ] {P : PreAbstractSimplicialComplex κ}
    (hP : P.faces = ∅) : (onFinsupp (𝕜 := ℝ) P).space = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨_, ⟨s, hs, -⟩, -⟩ := mem_space_iff.1 hx
  exact absurd (hP ▸ hs) (Set.notMem_empty s)

/-- An isomorphism of finite complexes gives a piecewise linear homeomorphism of the standard
realisations. -/
theorem finite_and_nonempty_plEquiv_of_isIsomorphic {X : PreAbstractSimplicialComplex V}
    {Y : PreAbstractSimplicialComplex W} (hX : X.faces.Finite) (h : X.IsIsomorphic Y) :
    Y.faces.Finite ∧ Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) X) (onFinsupp (𝕜 := ℝ) Y)) := by
  classical
  obtain ⟨e, he⟩ := h
  have hXv : ∀ {s : Finset V}, s ∈ X.faces → ∀ i ∈ s, i ∈ X.vertices := fun hs i hi =>
    (X.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  have hYv : ∀ {t : Finset W}, t ∈ Y.faces → ∀ i ∈ t, i ∈ Y.vertices := fun ht i hi =>
    (Y.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  obtain hempty | ⟨⟨w⟩⟩ := isEmpty_or_nonempty W
  · have hY0 : Y.faces = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      hempty.false (Y.isRelLowerSet_faces ht).1.choose
    have hX0 : X.faces = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨i, hi⟩ := (X.isRelLowerSet_faces hs).1
      exact hempty.false (e ⟨i, hXv hs i hi⟩ : W)
    have hfin : Y.faces.Finite := hY0 ▸ Set.finite_empty
    refine ⟨hfin, ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hX)
      (finite_faces_realisation hfin) 0 ?_⟩⟩
    rw [space_onFinsupp_eq_empty hX0, space_onFinsupp_eq_empty hY0]
    exact Set.bijOn_empty _
  let f : V → W := fun i => if hi : i ∈ X.vertices then e ⟨i, hi⟩ else w
  have himg : ∀ {s : Finset V}, (∀ i ∈ s, i ∈ X.vertices) → s.image f =
      (s.subtype (· ∈ X.vertices)).map (e.toEmbedding.trans (Function.Embedding.subtype _)) := by
    intro s hs
    ext y
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_subtype, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hs i hi, hi, by simp [f, hs i hi]⟩
    · rintro ⟨i, hiX, hi, rfl⟩
      exact ⟨i, hi, by simp [f, hiX]⟩
  have hY : Y.faces = (fun s => s.image f) '' X.faces := by
    refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
    · let s₀ : Finset X.vertices := (t.subtype (· ∈ Y.vertices)).map e.symm.toEmbedding
      have hs₀ : s₀.map (e.toEmbedding.trans (Function.Embedding.subtype _)) = t := by
        simp only [s₀, Finset.map_map]
        refine Eq.trans (congrArg (fun g => Finset.map g _) ?_)
          ((Finset.subtype_map_of_mem (hYv ht)))
        ext i
        simp
      have hs : s₀.map (Function.Embedding.subtype _) ∈ X.faces := (he s₀).2 (hs₀ ▸ ht)
      refine ⟨_, hs, ?_⟩
      show (s₀.map _).image f = t
      have hback : (s₀.map (Function.Embedding.subtype _)).subtype (· ∈ X.vertices) = s₀ := by
        ext i
        simp
      rw [himg (hXv hs), hback, hs₀]
    · rintro ⟨s, hs, rfl⟩
      show s.image f ∈ Y.faces
      rw [himg (hXv hs), ← he, Finset.subtype_map_of_mem (hXv hs)]
      exact hs
  refine ⟨hY ▸ hX.image _, nonempty_plEquiv_of_injOn hX (fun i hi j hj hij => ?_) hY⟩
  change i ∈ X.vertices at hi
  change j ∈ X.vertices at hj
  simp only [f, dif_pos hi, dif_pos hj] at hij
  exact congrArg Subtype.val (e.injective (Subtype.ext hij))

/-- The complexes along a chain of moves and isomorphisms stay finite and piecewise linearly
homeomorphic. -/
theorem finite_and_nonempty_plEquiv_of_chain {n : ℕ} {K K' : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite)
    (h : Relation.ReflTransGen (fun X Y =>
      IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K') :
    K'.faces.Finite ∧ Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K) (onFinsupp (𝕜 := ℝ) K')) := by
  induction h with
  | refl => exact ⟨hK, nonempty_plEquiv_of_injOn hK (f := id) (Set.injOn_id _) (by simp)⟩
  | @tail X Y _ hstep ih =>
    obtain ⟨hX, ⟨e⟩⟩ := ih
    rw [isBistellarMoveOfDim_iff, isBistellarMoveOfDim_iff] at hstep
    rcases hstep with ⟨A, B, hAB, -, rfl⟩ | ⟨A, B, hAB, -, hXY⟩ | hiso
    · obtain ⟨e'⟩ := hAB.nonempty_plEquiv hX
      exact ⟨finite_faces_bistellarFlip hX A B, ⟨e.trans e'⟩⟩
    · subst hXY
      have hY : Y.faces.Finite := by
        refine ((hX.union (A ∪ B).powerset.finite_toSet)).subset fun t ht => ?_
        by_cases hAt : A ⊆ t
        · refine Or.inr (Finset.mem_powerset.2 ?_)
          rcases (t \ A).eq_empty_or_nonempty with h0 | h0
          · exact (Finset.sdiff_eq_empty_iff_subset.1 h0).trans Finset.subset_union_left
          · have := (hAB.2.2.2.2 (t \ A) h0 Finset.disjoint_sdiff).1
              (by rwa [Finset.union_sdiff_of_subset hAt])
            exact sdiff_le_iff.1 this.1
        · exact Or.inl (Or.inl ⟨ht, hAt⟩)
      obtain ⟨e'⟩ := hAB.nonempty_plEquiv hY
      exact ⟨hY, ⟨e.trans e'.symm⟩⟩
    · obtain ⟨hY, ⟨e'⟩⟩ := finite_and_nonempty_plEquiv_of_isIsomorphic hX hiso
      exact ⟨hY, ⟨e.trans e'⟩⟩

end Chains

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {F : Type x} [AddCommGroup F] [Module ℝ F] [DecidableEq F]
  {V : Type u} [DecidableEq V] {W : Type v} [DecidableEq W]

/-- Bistellar moves, their inverses and simplicial isomorphisms preserve the PL type: if
triangulations `K` of `M` and `L` of `N` are joined by such a chain, then the closed PL manifolds
`M` and `N` are PL homeomorphic.

Route: a move is realised by starring the two sides at their barycentres, which gives one
complex (`PreAbstractSimplicialComplex.IsBistellarPair.nonempty_plEquiv`); isomorphisms are linear
maps; the maps are composed by `Geometry.SimplicialComplex.PLEquiv.trans`, which subdivides by
starring edges at the zeros of affine functions. -/
theorem nonempty_plEquiv_of_bistellar_chain_proved {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (hK : K.IsClosedCombinatorialManifold n) (hL : L.IsClosedCombinatorialManifold n)
    {M : Geometry.SimplicialComplex ℝ E} {N : Geometry.SimplicialComplex ℝ F}
    (hM : M.IsCombinatorialManifold n) (hN : N.IsCombinatorialManifold n)
    (φ : K.PLTriangulation M) (ψ : L.PLTriangulation N)
    (h : ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (fun X Y =>
        IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K' ∧
      IsIsomorphic K' L) :
    Nonempty (PLEquiv M N) := by
  obtain ⟨K', hchain, hiso⟩ := h
  obtain ⟨hK', ⟨e₁⟩⟩ := finite_and_nonempty_plEquiv_of_chain hK.1 hchain
  obtain ⟨-, ⟨e₂⟩⟩ := finite_and_nonempty_plEquiv_of_isIsomorphic hK' hiso
  exact ⟨(φ.toPLEquiv.symm.trans (e₁.trans e₂)).trans ψ.toPLEquiv⟩

/-- Pachner's theorem for closed manifolds: triangulations of PL homeomorphic closed PL
`n`-manifolds are related by a finite sequence of bistellar moves followed by a simplicial
isomorphism.  The vertices are taken in an infinite type, so that a move has new vertices to use.

Route: the source cites Pachner. The theorem of Alexander and Newman with which his proof begins,
that piecewise linearly homeomorphic complexes are joined by stellar exchanges, is
`Pachner.exists_chain_of_plEquiv`; hence the links of `K` are bistellar spheres
(`Pachner.hasSphereLinks_of_plEquiv`), and then each stellar exchange is a chain of bistellar moves
by shellings and induction on the link (`Pachner.Chain.chain_of_hasSphereLinks`); the renamings are
moved to the end (`Pachner.Chain.exists_moves_rename`). -/
theorem exists_bistellar_chain_of_plEquiv_proved {n : ℕ} [Infinite V]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {M : Geometry.SimplicialComplex ℝ E} {N : Geometry.SimplicialComplex ℝ F}
    (hM : M.IsCombinatorialManifold n) (hN : N.IsCombinatorialManifold n)
    (φ : K.PLTriangulation M) (ψ : L.PLTriangulation N)
    (h : Nonempty (PLEquiv M N)) :
    ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (IsBistellarMoveOfDim n) K K' ∧ IsIsomorphic K' L := by
  obtain ⟨e⟩ := h
  obtain ⟨f, hf, hch⟩ := exists_chain_of_plEquiv φ.finite_faces ψ.finite_faces
    ((φ.toPLEquiv.trans e).trans ψ.toPLEquiv.symm)
  obtain ⟨X, π, hmoves, hX⟩ := (hch.chain_of_hasSphereLinks n.succ_pos
    (hasSphereLinks_of_plEquiv φ.finite_faces hM φ.toPLEquiv)).exists_moves_rename
  obtain ⟨K', hKK', rfl⟩ := exists_reflTransGen_isBistellarMoveOfDim hmoves
  refine ⟨K', hKK', ?_⟩
  have heq : L.map (π.symm ∘ f) = K' := augment_injective <| by
    rw [augment_map, ← rename_rename, hX, rename_rename, Equiv.symm_comp_self, rename_id]
  have key := isIsomorphic_map L (f := π.symm ∘ f) (g := id)
    (π.symm.injective.comp_injOn hf) (Set.injOn_id _)
  rw [heq] at key
  have hid : L.map id = L :=
    PreAbstractSimplicialComplex.ext (by simp [PreAbstractSimplicialComplex.map])
  rwa [hid] at key

end Pachner
