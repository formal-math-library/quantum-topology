import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic
import Canon.Topology.Knot.Khovanov.Basic

open scoped DirectSum
open scoped TensorProduct

noncomputable section

universe u

namespace Khovanov.Frobenius

variable {𝕜 : Type} [Field 𝕜]
variable (Φ : CommFrobeniusAlgebra.{0, 0} 𝕜)
variable {C : Type u} [Fintype C] [DecidableEq C]

/-- The vertex space `A(D_v) = Φ^{⊗k}`: a tensor power of `Φ` whose factors are indexed by the
`k` circles that make up the resolution `ρ v`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
abbrev CircleModule (ρ : (C → Bool) → Set (ℝ × ℝ)) (v : C → Bool) : Type :=
  ⨂[𝕜] _ : ConnectedComponents (ρ v), Φ.carrier

/-- The map of tensor powers of `Φ` that splits one circle, for `q : T → S` two-to-one over that
circle and `t` a section of `q`. On the split circle `i` it is the coproduct
`Δ(a) = Δ(1) (a ⊗ 1)`, where the copairing element `Δ(1)` of `Φ` sits in the two factors over
`i`, one of which is `t i`; every other factor is carried across unchanged.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
def splitAlong {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (q : T → S) (t : S → T) :
    (⨂[𝕜] _ : S, Φ.carrier) →ₗ[𝕜] ⨂[𝕜] _ : T, Φ.carrier :=
  PiTensorProduct.mul
      (∑ b ∈ Finset.univ.filter fun b => t (q b) ≠ b,
        TensorProduct.lift
          (PiTensorProduct.mul.compl₁₂
            (PiTensorProduct.singleAlgHom (R := 𝕜) (A := fun _ : T => Φ.carrier)
              (t (q b))).toLinearMap
            (PiTensorProduct.singleAlgHom (R := 𝕜) (A := fun _ : T => Φ.carrier)
              b).toLinearMap)
          (Φ.form.frobeniusComul 1)) ∘ₗ
    ArcAlgebra.mergeAlong 𝕜 Φ.carrier t

/-- The condition that `φ` is a saddle map of `Φ` compatible with a relation `meets` between the
factors of its source and target. Either `φ` merges along a surjection `q : S → T` that glues a
single pair and satisfies `meets a (q a)`, or `φ` splits along a surjection `q : T → S` of the
same kind, with `meets (q b) b` and a chosen section.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
def IsSaddleAlong {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (meets : S → T → Prop)
    (φ : (⨂[𝕜] _ : S, Φ.carrier) →ₗ[𝕜] ⨂[𝕜] _ : T, Φ.carrier) : Prop :=
  (∃ q : S → T, (∀ i, meets i (q i)) ∧ Function.Surjective q ∧
    Fintype.card S = Fintype.card T + 1 ∧ φ = ArcAlgebra.mergeAlong 𝕜 Φ.carrier q) ∨
  ∃ (q : T → S) (t : S → T), (∀ j, meets (q j) j) ∧ Function.LeftInverse q t ∧
    Fintype.card T = Fintype.card S + 1 ∧ φ = splitAlong Φ q t

/-- The degree `n` part of the cube of `Φ`, namely `⊕_{|v| - m = n} A(D_v)`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
abbrev ChainGroup (ρ : (C → Bool) → Set (ℝ × ℝ)) (m n : ℤ) : Type u :=
  ⨁ w : Vertex C m n, CircleModule Φ ρ w.1

/-- The differential of the cube. It sends `a ∈ A(D_v)` to `d(a) = Σ ε(e) S_e(a)`, where
`e` runs over the edges leaving `v`, each turning the `0`-resolution at some `c` into the
`1`-resolution, `S_e` is the map on the edge and `ε` gives its sign.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
def differential {ρ : (C → Bool) → Set (ℝ × ℝ)}
    (saddle : ∀ v c, v c = false →
      CircleModule Φ ρ v →ₗ[𝕜] CircleModule Φ ρ (Function.update v c true))
    (ε : (C → Bool) → C → ℤˣ) (m n : ℤ) :
    ChainGroup Φ ρ m n →ₗ[𝕜] ChainGroup Φ ρ m (n + 1) :=
  DirectSum.toModule 𝕜 _ _ fun w => ∑ c : C, if h₀ : w.1 c = false then
    ((ε w.1 c : ℤ) • ((DirectSum.lof 𝕜 (Vertex C m (n + 1)) (fun w' => CircleModule Φ ρ w'.1)
      ⟨Function.update w.1 c true, by
        have hdeg := w.2
        have hset : (Finset.univ.filter fun y => Function.update w.1 c true y = true) =
            insert c (Finset.univ.filter fun y => w.1 y = true) := by
          ext y
          by_cases hy : y = c
          · simp only [Function.update_apply, Bool.if_true_left,
              Bool.or_eq_true, decide_eq_true_eq, hy, Finset.mem_filter,
              Finset.mem_univ, h₀, Bool.false_eq_true, or_false,
              and_self, Finset.mem_insert, and_false]
          · simp only [Function.update_apply, Bool.if_true_left,
              Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter,
              Finset.mem_univ, hy, false_or, true_and, Finset.mem_insert]
        rw [hset,
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_filter, Finset.mem_univ, h₀,
              Bool.false_eq_true, and_false, not_false_eq_true])]
        push_cast; omega⟩ : _ →ₗ[𝕜] ChainGroup Φ ρ m (n + 1)) ∘ₗ saddle w.1 c h₀)) else 0

end Khovanov.Frobenius

namespace Khovanov.PlaneDiagram

variable (P : PlaneDiagram)
variable {𝕜 : Type} [Field 𝕜] (Φ : CommFrobeniusAlgebra.{0, 0} 𝕜)

/-- The data of the cube that the TQFT of `Φ` assigns to the oriented diagram `P`. It consists of
a cube of resolutions of `P`, a saddle map of `Φ` for each edge, taken at the crossing `c` along
the components that meet away from the smoothing disc at `c`, and signs on the edges for which
`d² = 0`.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
structure FrobeniusCube where
  /-- The underlying cube: each resolution `P(v)`, together with the discs of smoothing. -/
  cube : P.ResolutionCube
  /-- The linear map `A(S_e) : A(P_v) → A(P_{v[c := 1]})` on an edge. -/
  edge : ∀ v c, v c = false →
    Frobenius.CircleModule Φ cube.res v →ₗ[𝕜]
      Frobenius.CircleModule Φ cube.res (Function.update v c true)
  /-- Each `A(S_e)` is the product `m` or the coproduct `Δ` of `Φ`, matching up components that
  meet outside the smoothing disc. -/
  isSaddleAlong : ∀ v c h₀, open scoped Classical in
    Frobenius.IsSaddleAlong Φ (ComponentsMeetOff (cube.disc c.1)) (edge v c h₀)
  /-- The sign `(-1)^{s(e)}`, for `e` the edge that starts at `v` and changes `c`. -/
  sign : (P.crossingFinset → Bool) → P.crossingFinset → ℤˣ
  /-- The differential squares to zero: `d² = 0`. -/
  d_comp_d : ∀ m n,
    Frobenius.differential Φ edge sign m (n + 1) ∘ₗ
      Frobenius.differential Φ edge sign m n = 0

variable {P Φ}

/-- The complex `CKh(P)` that the TQFT of `Φ` gives for `P`. Its group in degree `n` is
`⊕_{|v| - n₋ = n} A(P_v)`, with `n₋` counting the negative crossings of `P`, and its differential
is that of the cube.
See more: Rasmussen, Khovanov homology and the slice genus, §2.1, unnumbered, equation (1).
Catalogue: qt-con-khovanov-complex-of-a-commutative-frobenius-algebra. -/
def FrobeniusCube.orientedComplex (B : P.FrobeniusCube Φ) :
    CochainComplex (ModuleCat.{0} 𝕜) ℤ :=
  let negs : ℤ := (Finset.univ.filter fun x => P.crossingUnit x = -1).card
  CochainComplex.of
    (fun j => ModuleCat.of 𝕜 (Frobenius.ChainGroup Φ B.cube.res negs j))
    (fun j => ModuleCat.ofHom (Frobenius.differential Φ B.edge B.sign negs j))
    (fun j => by
      rw [← ModuleCat.ofHom_comp, B.d_comp_d negs j, ModuleCat.ofHom_zero])

end Khovanov.PlaneDiagram
