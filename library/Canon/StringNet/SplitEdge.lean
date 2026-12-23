import Canon.Lemmas.StringNet.HalvedMap
import Canon.Lemmas.StringNet.LoopedVertex
import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.StringNet.SplitEdgeSite
import Canon.TensorCat.OrthonormalFamily
import Canon.TensorCat.UnitarySpherical
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Levin–Wen Hamiltonian

Let `C` be a unitary fusion category with its canonical spherical structure and `Γ` a graph on a
closed oriented surface whose faces are discs. In the Levin–Wen model every link of `Γ` carries a
simple object and every vertex a spin. The Hamiltonian asks that the spins have the labels of the
links and that a loop around any plaquette can be added for the price of its dimension.

## Main definitions

* `StringNet.loopAmplitude`: the contraction of a loop around a plaquette.
* `StringNet.latticeHamiltonian`: the Hamiltonian, with whole or with split links.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory

section Amplitude

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
  (first : {a : V → D // ∀ v, Γ.vert (a v) = v})

open Classical in
/-- The matrix element of the local part of `B_p` between vertex vectors `ψ` for the labels `l`
and `χ` for the labels `l'`, which differ only on the boundary of `p`: for every colour `Y` of the
loop, with weight `d_Y / D`, `D` the sum of the squares of the dimensions, the loop is merged into
the links on the boundary by dual bases for the trace pairing, with weight `√(d d')` for the old
and the new label of each of them, and the vertices on the boundary are paired with the `χ` by
the inner product of the vertex spaces. Away from the boundary the space of a link next to the
loop is a line, so the sum over the dual bases is one over the links of the boundary.

See more: qiu-wang-ground-subspaces-codes p.16
See more: koenig-kuperberg-reichardt-tv-codes p.31
Convention: qiu-wang's vertex `v` and faces are the plaquette and vertices of the dual graph; the contraction is read as a matrix element, the words of the vertices starting from `first`. -/
@[nolint unusedArguments]
noncomputable def loopAmplitude [IsUnitarySphericalFusion C] (p : F) (l l' : E → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (ψ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v.1)
    (χ : ∀ v : {v // PlaquetteHasVertex Γ p v},
      𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v.1) : ℂ :=
  (PivotalCategoryB.categoryDim ℂ fun i : SimpleClass C => i.out)⁻¹ *
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out *
      ((∏ e ∈ Finset.univ.filter (PlaquetteHasLink Γ p),
          (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l e).out).re : ℂ) *
            (Real.sqrt (PivotalCategoryB.scalarDim ℂ (l' e).out).re : ℂ)) *
        ∑ s : ∀ e, Fin (Module.finrank ℂ
            (loopColour o (loopAt p i.out) (fun e => (l e).out) e ⟶ (l' e).out)),
          ∏ v : {v // PlaquetteHasVertex Γ p v},
            daggerInner (loopedVertex Γ o first p i.out l l' hl s v.1 (ψ v)) (χ v))

end Amplitude

section Plaquette

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The spin of the vertex `v` is stable: its labels are those of the links at `v`. -/
def IsStable (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) (v : V) : Prop :=
  ∀ h, (c (Sum.inr v)).1 h = (c (Sum.inl (Γ.edge h.1))).down

/-- The morphism at a vertex with a stable spin. -/
noncomputable def stableVertex (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
    (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) (v : V) (hv : IsStable c v) :
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v))
      (fun e => (c (Sum.inl e)).down.out) v :=
  B _ (c (Sum.inr v)).2 ≫ eqToHom ((congrArg (vertexWord C Γ o first v) (funext hv)).trans
    (vertexWord_edge (fun e => (c (Sum.inl e)).down) v))

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

open Classical in
/-- The matrix element, from `c` to `c'`, of the plaquette operator `B_p`. It is zero if a spin at
a corner of `p` is not stable or if `c` and `c'` differ away from the boundary of `p`. -/
noncomputable def plaquetteEntry (p : F)
    (c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) : ℂ :=
  if h : (∀ e, ¬ PlaquetteHasLink Γ p e → c' (Sum.inl e) = c (Sum.inl e)) ∧
      (∀ v, ¬ PlaquetteHasVertex Γ p v → c' (Sum.inr v) = c (Sum.inr v)) ∧
      ∀ v, PlaquetteHasVertex Γ p v → IsStable c v ∧ IsStable c' v then
    loopAmplitude Γ o first p (fun e => (c (Sum.inl e)).down) (fun e => (c' (Sum.inl e)).down)
      (fun e he => congrArg ULift.down (h.1 e he))
      (fun v => stableVertex B.1 c v.1 (h.2.2 v.1 v.2).1)
      (fun v => stableVertex B.1 c' v.1 (h.2.2 v.1 v.2).2)
  else 0

end Plaquette

end StringNet

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory TensorCat DaggerCategory StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {D V E F : Type t}

/-- A configuration of split links on `Γ` as one of whole links on the graph with a new vertex in
the middle of every link. The spin in the middle of a link has the label of one half on both sides.
So it is stable exactly if the two halves have the same label. -/
noncomputable def halvedConfig [Finite D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
    {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) : ∀ s : D ⊕ (V ⊕ E),
      SplitEdgeSite C (halved Γ) (halvedOrientation o) (halvedFirst o first) false s
  | Sum.inl h => c (Sum.inl h)
  | Sum.inr (Sum.inl v) => ⟨(c (Sum.inr v)).1 ∘ oldDart v, Fin.cast (congrArg
      (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (vertexWord_halved_inl o first v _).symm)
        (c (Sum.inr v)).2⟩
  | Sum.inr (Sum.inr e) => ⟨fun _ => (c (Sum.inl (posDart Γ.dual o e))).down,
      Fin.cast (finrank_vertexWord_halved_inr o first e _).symm 0⟩

open Classical in
/-- The matrix of the Hamiltonian `∑ (1 - Q_v) + ∑ (1 - B_p)` on configurations of whole links. -/
noncomputable def hamiltonianMatrix [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [PivotalCategoryB C] [DaggerCategory C] [IsUnitarySphericalFusion C] [Fintype D] [Fintype V]
    [Fintype E] [Fintype F] (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v})
    (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
      ∀ W, IsOrthonormalFamily (B W)}) :
    Matrix (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
      (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) ℂ :=
  (∑ v, (1 - Matrix.diagonal fun c => if IsStable c v then 1 else 0)) +
    ∑ p, (1 - Matrix.of fun c' c => plaquetteEntry B p c c')

end Supplements.LevinWen

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

open Classical Supplements.LevinWen in
/-- The Levin–Wen Hamiltonian `∑ (1 - Q_v) + ∑ (1 - B_p)` of a unitary fusion category `C` and a
graph `Γ` on a closed oriented surface whose faces are discs. It acts on configurations: every link
has a label, a simple object, and every vertex a spin, which consists of a label for each leg and a
vector of an orthonormal basis `B` of the space of morphisms from the unit to their product. `Q_v`
keeps a configuration if the spin at `v` is stable, that is if its labels are those of the links.
`B_p = ∑ (d_i / D) B_p^i`, with `D` the sum of the `d_i²`. If a spin at a corner of the plaquette
`p` is not stable, `B_p^i` is zero. Otherwise it fuses a loop of colour `i` into the boundary of
`p`. Spins that are not stable count as states here. Where a source admits stable spins alone, the
sum over the vertices vanishes and is left out.

If `split` is true, this is done for the graph with a new vertex in the middle of every link. So
each half of a link has a label, and the terms of the new vertices ask that the halves agree. Where
they agree, the operator is that of whole links, up to a phase for each configuration.

See more: kitaev-kong-models-gapped-boundaries p.9
See more: kitaev-kong-models-gapped-boundaries p.7
See more: levin-wen-detecting-topological-order p.5
Convention: vertices have any valence. `split = true` is the model of the graph with a vertex of valence two in the middle of every link, as levin-wen cut the links that cross the boundary of a region in two. A stable spin there has one state for each label, so it has no site of its own. -/
noncomputable def latticeHamiltonian {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
    {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
    (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
    (first : {a : V → D // ∀ v, Γ.vert (a v) = v})
    (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
      ∀ W, IsOrthonormalFamily (B W)}) (split : Bool := false) :
    EuclideanSpace ℂ (∀ s, SplitEdgeSite C Γ o first split s) →L[ℂ]
      EuclideanSpace ℂ (∀ s, SplitEdgeSite C Γ o first split s) :=
  match split with
  | false => Matrix.toEuclideanCLM (𝕜 := ℂ) (hamiltonianMatrix Γ o first B)
  | true => Matrix.toEuclideanCLM (𝕜 := ℂ) ((hamiltonianMatrix (halved Γ) (halvedOrientation o)
      (halvedFirst o first) B).submatrix halvedConfig halvedConfig)

end StringNet
