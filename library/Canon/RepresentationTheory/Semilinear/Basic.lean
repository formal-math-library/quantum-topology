import Canon.RingTheory.FormalGroup.GaloisDescent
import Mathlib.Algebra.Group.Action.Units
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.Matrix

open Module groupCohomology

universe u v w

/-- A *`B`-representation* of a topological group `G`, `B` a topological commutative ring on which
`G` acts continuously by ring automorphisms: a `B`-module `X` of finite type, with its canonical
topology (the module topology, that of a quotient of `Bⁿ`), and an additive action of `G` on `X`
that is semilinear (`g(λx) = g(λ)g(x)`) and continuous (`G × X → X`). The standing assumptions on
`G` and `B` are binders of the structure, so they are part of its signature.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.2.
Catalogue: nt-def-semilinear-representation. -/
structure SemilinearRep (G : Type u) (B : Type v) (X : Type w) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [MulSemiringAction G B] [ContinuousSMul G B] [AddCommGroup X] [Module B X]
    [TopologicalSpace X] [IsModuleTopology B X] where
  /-- The action of `G` on `X` by additive maps. -/
  act : G →* AddMonoid.End X
  /-- `X` is a `B`-module of finite type. -/
  finite : Module.Finite B X
  /-- Semilinearity: `g(λx) = g(λ)g(x)`. -/
  act_smul (g : G) (b : B) (x : X) : act g (b • x) = (g • b) • act g x
  /-- Continuity of `G × X → X`. -/
  continuous_act : Continuous fun q : G × X => act q.1 q.2

namespace Matrix

variable (G : Type u) (B : Type v) [Group G] [CommRing B] [MulSemiringAction G B]
  (n : Type w) [Fintype n] [DecidableEq n]

/-- `G` acts on square matrices over `B` entrywise, `g(P)_{ij} = g(P_{ij})`; as `G` acts on `B` by
ring automorphisms, `g(PQ) = g(P)g(Q)` and `g(1) = 1`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered
(construction preceding Proposition 2.6).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
instance instMulDistribMulActionEntrywise : MulDistribMulAction G (Matrix n n B) where
  toMulAction := inferInstance
  smul_mul g P Q := by
    ext i j
    simp only [smul_apply, mul_apply, Finset.smul_sum, smul_mul']
  smul_one g := by
    ext i j
    rw [smul_apply, one_apply]
    split_ifs <;> simp only [smul_one, smul_zero]

/-- The entrywise action of `G` on `GL_n(B)`, the coefficient group of the cocycle of a free
`B`-representation.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered
(construction preceding Proposition 2.6).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
instance instMulDistribMulActionGL : MulDistribMulAction G (GL n B) :=
  Units.mulDistribMulActionRight

end Matrix

namespace SemilinearRep

variable {G : Type u} {B : Type v} {X : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction G B] [ContinuousSMul G B] [AddCommGroup X] [Module B X]
  [TopologicalSpace X] [IsModuleTopology B X] (ρ : SemilinearRep G B X)

/-- A *free* `B`-representation: its underlying `B`-module is free (of finite rank, since it is of
finite type). A property of the module `X`, not of the action.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.3.
Catalogue: nt-def-free-b-representation-of-g. -/
def IsFree (_ρ : SemilinearRep G B X) : Prop :=
  Module.Free B X

/-- The matrix `α(g) = (a_{ij}(g))` of `g` in a basis `e₁, …, e_d` of `X`:
`g(e_j) = Σᵢ a_{ij}(g) eᵢ`, i.e. `a_{ij}(g)` is the `i`-th coordinate of `g(e_j)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered
(construction preceding Proposition 2.6).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
noncomputable def cocycleMatrix {d : ℕ} (e : Basis (Fin d) B X) (g : G) :
    Matrix (Fin d) (Fin d) B :=
  Matrix.of fun i j => e.repr (ρ.act g (e j)) i

/-- The continuous `1`-cocycle `α : G → GL_d(B)` of `X` in the basis `e`:
`α(gh) = α(g) · g(α(h))` (Serre's convention), `α(g)` invertible with inverse `g(α(g⁻¹))`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered
(construction preceding Proposition 2.6).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
noncomputable def cocycle {d : ℕ} (e : Basis (Fin d) B X) : ContinuousCocycle₁ G (GL (Fin d) B) :=
  have hmul : ∀ g h : G,
      ρ.cocycleMatrix e (g * h) = ρ.cocycleMatrix e g * g • ρ.cocycleMatrix e h := by
    intro g h
    ext i j
    have hgh : ρ.act (g * h) (e j) = ρ.act g (ρ.act h (e j)) :=
      congrArg (fun f : AddMonoid.End X => f (e j)) (map_mul ρ.act g h)
    have key : ρ.act (g * h) (e j) = ∑ k, (g • e.repr (ρ.act h (e j)) k) • ρ.act g (e k) := by
      rw [hgh]
      conv_lhs => rw [← e.sum_repr (ρ.act h (e j))]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => ρ.act_smul g _ _
    simp only [cocycleMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, key, map_sum,
      map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hone : ρ.cocycleMatrix e 1 = 1 := by
    ext i j
    have h1 : ρ.act 1 (e j) = e j := congrArg (fun f : AddMonoid.End X => f (e j)) (map_one ρ.act)
    rw [cocycleMatrix, Matrix.of_apply, h1, e.repr_self, Finsupp.single_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
    · simp only [hij.symm, ↓reduceIte, hij]
  have hinv : ∀ g : G, ρ.cocycleMatrix e g * g • ρ.cocycleMatrix e g⁻¹ = 1 := fun g => by
    rw [← hmul, mul_inv_cancel, hone]
  have hcont : ∀ i j, Continuous fun g : G => ρ.cocycleMatrix e g i j := fun i j =>
    ((IsModuleTopology.continuous_of_linearMap (e.coord i)).comp
      (ρ.continuous_act.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : G => e j))) :
      Continuous fun g : G => e.coord i (ρ.act g (e j)))
  { toFun := fun g => ⟨ρ.cocycleMatrix e g, g • ρ.cocycleMatrix e g⁻¹, hinv g,
      mul_eq_one_comm.mp (hinv g)⟩
    continuous_toFun := by
      refine Units.continuous_iff.2
        ⟨(continuous_matrix hcont : Continuous fun g : G => ρ.cocycleMatrix e g),
          continuous_matrix fun i j => ?_⟩
      exact (continuous_id.smul ((hcont i j).comp continuous_inv) :
        Continuous fun g : G => g • ρ.cocycleMatrix e g⁻¹ i j)
    map_mul' := fun g h => Units.ext (hmul g h) }

/-- The class `[X] ∈ H¹_cont(G, GL_d(B))` of a free `B`-representation, computed in the basis `e`;
another basis gives a cohomologous cocycle `P⁻¹ α(g) g(P)` (a characterisation, stated later).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered
(construction preceding Proposition 2.6).
Catalogue: nt-con-the-1-cocycle-attached-to-a-free-b-representation-and-basis. -/
noncomputable def cohomologyClass {d : ℕ} (e : Basis (Fin d) B X) : ContinuousH1 G (GL (Fin d) B) :=
  Quotient.mk _ (ρ.cocycle e)

/-- A free `B`-representation is *trivial* if `X` has a basis of `G`-invariant vectors
(equivalently, `X ≅ B^d` with the coordinatewise action; a characterisation, stated later).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 2.5.
Catalogue: nt-def-trivial-representation-b-admissibility-sense. -/
def IsTrivial : Prop :=
  ∃ (d : ℕ) (e : Basis (Fin d) B X), ∀ (g : G) (i : Fin d), ρ.act g (e i) = e i

/-- When `G` acts trivially on `B`, a `B`-representation is a *linear representation*: each `g`
acts `B`-linearly, giving Mathlib's `Representation B G X`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.1.1, unnumbered.
Catalogue: nt-not-linear-representation-trivial-g-action-on-b. -/
def toRepresentation (h : ∀ (g : G) (b : B), g • b = b) : Representation B G X where
  toFun g :=
    { toFun := ρ.act g
      map_add' := map_add (ρ.act g)
      map_smul' := fun b x => by rw [ρ.act_smul, h, RingHom.id_apply] }
  map_one' := LinearMap.ext fun x =>
    (congrArg (fun f : AddMonoid.End X => f x) (map_one ρ.act) : ρ.act 1 x = x)
  map_mul' g g' := LinearMap.ext fun x =>
    (congrArg (fun f : AddMonoid.End X => f x) (map_mul ρ.act g g') :
      ρ.act (g * g') x = ρ.act g (ρ.act g' x))

end SemilinearRep
