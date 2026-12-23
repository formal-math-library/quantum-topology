import Canon.Knot.LabelledPairing

/-!
# A type represented by no face forces a Scharlemann cycle

For two labelled graphs on spheres with the same edges, a type of the first that none of its faces
represents gives a Scharlemann cycle in the second.
-/

namespace Knot.LabelledGraph

universe u v w x

/-- An unrepresented type forces a Scharlemann cycle. Let `Γ` and `Γ'` be paired labelled graphs,
`Γ'` with a nonempty finite set of vertices, each with `n` endpoints, and `Γ` with at most `n`
vertices and with the faces `face` on the sphere. Suppose that `Γ'` is planar in the combinatorial
sense: `face'` follows corners, every simple cycle separates, and any two faces are joined across
edges. If a type with the period of the labels is represented by no face of `Γ`, then `Γ'` has a
Scharlemann cycle bounding a single face.

That `Γ` lies on a sphere is part of what an intersection graph is, its surface being a punctured
sphere, and it cannot be left out: for a graph on a torus, with its boundary walks as faces, the
claim is false.

Convention: `Γ` and its faces lie on a sphere (`IsSphereFaceMap`), as intersection graphs do; without this hypothesis the claim is false (graph on a torus with two disc faces: test `exists_pairing_torus_without_scharlemann`); `Γ'` is planar in the combinatorial sense.
Catalogue: qt-thm-w-port-exists-scharlemann-cycle-of-not-uniform -/
theorem exists_isScharlemannCycle_of_not_isRepresentedBy {V : Type u} {W : Type v}
    {F : Type w} {F' : Type x} [Finite V] [Finite W] [Nonempty W] [Fintype F] [Finite F']
    {m n : ℕ} [NeZero m] [NeZero n] {Γ : LabelledGraph V m} {Γ' : LabelledGraph W n}
    (P : Pairing Γ Γ') (hcard : Nat.card V ≤ n)
    {face : V × ZMod m → F} (hΓ : Γ.IsSphereFaceMap face)
    {face' : W × ZMod n → F'} (hface : Γ'.IsFaceMap face') (hsep : Γ'.CyclesSeparate face')
    (hconn : ∀ c c', Γ'.SameRegion face' ∅ (face' c) (face' c'))
    {τ : ZMod m → ℤˣ} (hτ : Function.Periodic τ P.shift)
    (hrep : ∀ f, ¬ Γ.IsRepresentedBy face τ f) :
    ∃ (p : ℕ) (_ : NeZero p) (v : ZMod p → W) (i : ZMod n),
      Γ'.IsScharlemannCycle face' Set.univ v i :=
  sorry

end Knot.LabelledGraph
