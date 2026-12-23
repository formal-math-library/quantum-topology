import Canon.Other.Proofs.Lemmas.StateSum.Contract

/-!
# Contractions carried along a map of complexes

Along an injective map of vertices the kept simplices are written with their vertices mapped one by
one, so that labels, state spaces and contractions over kept triangles agree.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t t'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C]
  {V : Type t} [DecidableEq V] [Fintype V] {W : Type t'} [DecidableEq W] [Fintype W]
  (M : OrientedSingularManifold V) (N : OrientedSingularManifold W) (e : V ↪ W)

/-- A tuple of vertices is an increasing simplex of `N`. -/
abbrev IsSimplexTuple {n : ℕ} (g : Fin (n + 1) → W) : Prop :=
  (∀ i j : Fin (n + 1), i < j → N.rel (g i) (g j)) ∧ Finset.univ.image g ∈ N.faces

/-- The map keeps every edge with its order. -/
abbrev KeepsEdges : Prop :=
  ∀ s : M.Simplex 1, IsSimplexTuple N ![e (s.1 0), e (s.1 1)]

variable {M N e} (he : KeepsEdges M N e) (l : N.Simplex 1 → C)

/-- The image of an edge. -/
def mapEdge (s : M.Simplex 1) : N.Simplex 1 :=
  ⟨![e (s.1 0), e (s.1 1)], he s⟩

/-- The labelling pulled back to the old edges. -/
abbrev pullLabel (s : M.Simplex 1) : C :=
  l (mapEdge he s)

open Classical in
/-- States pulled back to the old triangles, zero on those that are not kept. -/
noncomputable def pullStates (S : States N l) : States M (pullLabel he l) := fun s =>
  if h : IsSimplexTuple N ![e (s.1 0), e (s.1 1), e (s.1 2)] then
    S ⟨![e (s.1 0), e (s.1 1), e (s.1 2)], h⟩
  else (0, 0)

variable {he l}

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategory C] in
/-- The pulled back states at a kept triangle. -/
theorem pullStates_apply (S : States N l) (s : M.Simplex 2)
    (h : IsSimplexTuple N ![e (s.1 0), e (s.1 1), e (s.1 2)]) :
    pullStates he l S s = S ⟨![e (s.1 0), e (s.1 1), e (s.1 2)], h⟩ :=
  dif_pos h

variable [IsFiniteSemisimpleSpherical k C]

open Classical in
/-- A contraction over the images of kept triangles, of an integrand seeing only kept states, is
one over the kept triangles. -/
theorem contract_map {K : Finset (M.Simplex 2)} {K' : Finset (N.Simplex 2)}
    (hK : ∀ s ∈ K, IsSimplexTuple N ![e (s.1 0), e (s.1 1), e (s.1 2)])
    (hK' : ∀ t, t ∈ K' ↔ ∃ s ∈ K, t.1 = ![e (s.1 0), e (s.1 1), e (s.1 2)])
    (F : States M (pullLabel he l) → k) (S : States N l) :
    contract k N l K' (fun S => F (pullStates he l S)) S =
      contract k M (pullLabel he l) K F (pullStates he l S) := by
  have hinj : ∀ {s s' : M.Simplex 2}, (![e (s.1 0), e (s.1 1), e (s.1 2)] : Fin 3 → W) =
      ![e (s'.1 0), e (s'.1 1), e (s'.1 2)] → s = s' := fun {s s'} h =>
    Subtype.ext (funext fun i => e.injective (by fin_cases i <;>
      first | exact congrFun h 0 | exact congrFun h 1 | exact congrFun h 2))
  let E : K ≃ K' := Equiv.ofBijective
    (fun s => ⟨⟨_, hK s.1 s.2⟩, (hK' _).2 ⟨s.1, s.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (hinj (congrArg (fun t : K' => t.1.1) h)), fun t => by
      obtain ⟨s, hs, h⟩ := (hK' t.1).1 t.2
      exact ⟨⟨s, hs⟩, Subtype.ext (Subtype.ext h.symm)⟩⟩
  simp only [contract]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun t : K' => Fin (stateRank k N l t)) E) _ _
    fun j => ?_
  refine congrArg F (funext fun s => ?_)
  by_cases hs : s ∈ K
  · have hv := hK s hs
    have hmem : (⟨_, hv⟩ : N.Simplex 2) ∈ K' := (hK' _).2 ⟨s, hs, rfl⟩
    refine (dif_pos hs).trans (((pullStates_apply _ s hv).trans ?_).symm)
    refine (dif_pos hmem).trans (congrArg (basisPair k N l ⟨_, hv⟩) ?_)
    exact Equiv.piCongrLeft_apply_apply (fun t : K' => Fin (stateRank k N l t)) E j ⟨s, hs⟩
  · refine (dif_neg hs).trans ?_
    by_cases hv : IsSimplexTuple N ![e (s.1 0), e (s.1 1), e (s.1 2)]
    · have hmem : (⟨_, hv⟩ : N.Simplex 2) ∉ K' := fun h' => by
        obtain ⟨s', hs', he'⟩ := (hK' _).1 h'
        have he'' : (![e (s.1 0), e (s.1 1), e (s.1 2)] : Fin 3 → W) =
            ![e (s'.1 0), e (s'.1 1), e (s'.1 2)] := he'
        exact hs (hinj he'' ▸ hs')
      refine (pullStates_apply _ s hv).trans ((pullStates_apply _ s hv).trans ?_).symm
      exact dif_neg hmem
    · simp only [pullStates]
      congr 1
      funext h
      exact absurd h hv

/-- A kept tetrahedron with the same sign has the same value on the pulled back states. -/
theorem tetrahedronValue_map (S : States N l) (τ : M.Simplex 3) (τ' : N.Simplex 3)
    (hτ : τ'.1 = ![e (τ.1 0), e (τ.1 1), e (τ.1 2), e (τ.1 3)]) (hsign : N.sign τ' = M.sign τ) :
    tetrahedronValue k N l (fun s => (S s).1) (fun s => (S s).2) τ' =
      tetrahedronValue k M (pullLabel he l) (fun s => (pullStates he l S s).1)
        (fun s => (pullStates he l S s).2) τ := by
  obtain ⟨g, hg⟩ := τ
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = ![a, b, c, d] :=
    ⟨g 0, g 1, g 2, g 3, funext fun i => by fin_cases i <;> rfl⟩
  obtain ⟨g', hg'⟩ := τ'
  obtain rfl : g' = ![e a, e b, e c, e d] := hτ
  let τ : M.Simplex 3 := ⟨![a, b, c, d], hg⟩
  let τ' : N.Simplex 3 := ⟨![e a, e b, e c, e d], hg'⟩
  have cm : ∀ x y z : V, (∃ i, (τ.face i).1 = ![x, y, z]) →
      (∀ i j : Fin 3, i < j → M.rel (![x, y, z] i) (![x, y, z] j)) ∧
        Finset.univ.image ![x, y, z] ∈ M.faces := fun x y z ⟨i, hi⟩ => hi ▸ (τ.face i).2
  have cn : ∀ x y z : W, (∃ i, (τ'.face i).1 = ![x, y, z]) → IsSimplexTuple N ![x, y, z] :=
    fun x y z ⟨i, hi⟩ => hi ▸ (τ'.face i).2
  have m023 := cm a c d ⟨1, funext fun i => by fin_cases i <;> rfl⟩
  have m012 := cm a b c ⟨3, funext fun i => by fin_cases i <;> rfl⟩
  have m123 := cm b c d ⟨0, funext fun i => by fin_cases i <;> rfl⟩
  have m013 := cm a b d ⟨2, funext fun i => by fin_cases i <;> rfl⟩
  have n023 := cn (e a) (e c) (e d) ⟨1, funext fun i => by fin_cases i <;> rfl⟩
  have n012 := cn (e a) (e b) (e c) ⟨3, funext fun i => by fin_cases i <;> rfl⟩
  have n123 := cn (e b) (e c) (e d) ⟨0, funext fun i => by fin_cases i <;> rfl⟩
  have n013 := cn (e a) (e b) (e d) ⟨2, funext fun i => by fin_cases i <;> rfl⟩
  rw [tetrahedronValue_literal _ _ (e a) (e b) (e c) (e d) hg' n023 n012 n123 n013,
    tetrahedronValue_literal _ _ a b c d hg m023 m012 m123 m013, hsign,
    pullStates_apply S ⟨![a, c, d], m023⟩ n023, pullStates_apply S ⟨![a, b, c], m012⟩ n012,
    pullStates_apply S ⟨![b, c, d], m123⟩ n123, pullStates_apply S ⟨![a, b, d], m013⟩ n013]
  rfl

end Canon.StateSum
