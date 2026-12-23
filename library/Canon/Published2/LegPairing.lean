import Canon.FiniteTypeFoundations.JacobiCategory.DisjointUnion
import Canon.Jacobi.Contract
import Canon.Jacobi.InnerProduct
import Canon.Jacobi.Truncation
import Canon.Lemmas.Links2.JacobiDiagram.SharedLegs
import Canon.Lemmas.LMO.UnionGraft

/-!
# Gluing the legs of uni-trivalent graphs

The spaces `Jacobi.Space R L` consist of the combinations of uni-trivalent graphs whose legs are
named by `L`, modulo AS and IHX. Two such graphs are glued along the legs with common names. In the
spaces `FiniteTypeFoundations.DiagramSpace R X` the legs are only marked, by elements of `X`, and
two graphs are paired by gluing their legs in all ways that respect the marks. A circle without
vertices that closes up counts as a scalar `δ`.

## Main definitions

* `Published2.LegPairing.internalPart`: the part of given internal degree, spanned by the graphs
  with that number of trivalent vertices.
* `Published2.LegPairing.fuse`: two graphs glued along the legs that they have in common.
* `Published2.LegPairing.pairing`: the pairing of two graphs with marked legs, the sum of all ways
  of gluing the legs of one to the legs of the other.
-/

open Jacobi FiniteTypeFoundations

noncomputable section

namespace Published2.LegPairing

variable (R : Type*) [CommRing R]

/-- The **part of internal degree `d`** of the space of uni-trivalent graphs with legs `L` modulo
AS and IHX: the span of the classes of the graphs with exactly `d` internal, that is trivalent,
vertices. The relations AS and IHX keep the number of vertices, so that the space is the direct
sum of these parts.

See more: chm-functorial-lmo-invariant p.14
Convention: the number of trivalent vertices itself, not half of it; each leg has its own name and the legs are not counted. -/
def internalPart (L : Type*) [DecidableEq L] (d : ℕ) : Submodule R (Space R L) :=
  Space.trivalentPart R L d

section Named

variable {A L M : Type*} [DecidableEq A] [DecidableEq L] [DecidableEq M] [Fintype A] [Fintype L]
  [Fintype M]

/-- The **fusion** of two uni-trivalent graphs along the legs `A`, the graphical form of the
contraction of two tensors: of two graphs with legs `A ⊕ L` and `A ⊕ M` each leg `a` of the first
is glued to the leg `a` of the second, and the legs `L` and `M` stay free. Every circle without
vertices that closes up is removed and counts as the factor `δ`.

See more: bgrt-aarhus-integral-rational p.11
Convention: every leg has its own name, so that there is one way of gluing; a circle without vertices counts as the scalar `δ`. -/
def fuse (δ : R) : Space R (A ⊕ L) →ₗ[R] Space R (A ⊕ M) →ₗ[R] Space R (L ⊕ M) :=
  (Space.union R).compr₂ (Space.relabelLegs R (JacobiDiagram.unsharedEquiv A L M) ∘ₗ
    Space.contract R δ (JacobiDiagram.exchangeShared A L M) fun z =>
      JacobiDiagram.exchangeShared_involutive A L M z)

end Named

section Marked

variable {L M L' M' X : Type} [DecidableEq L] [DecidableEq M] [DecidableEq L'] [DecidableEq M']
  [Fintype L] [Fintype M] [Fintype L'] [Fintype M']

open Classical in
/-- The sum of all ways of gluing the legs `L` of a first graph, marked by `c`, to the legs `M` of
a second graph, marked by `d`: one term for every bijection `φ` from `L` to `M` that respects the
marks, in which each leg `l` of the first graph is glued to the leg `φ l` of the second. -/
def glueMarked (δ : R) (c : L → X) (d : M → X) : Space R L →ₗ[R] Space R M →ₗ[R] Space R Empty :=
  ∑ φ : {φ : L ≃ M // ∀ l, d (φ l) = c l}, (Space.union R).compr₂
    (Space.relabelLegs R (Equiv.equivEmpty _) ∘ₗ
      Space.contract R δ (pairLegs φ.1) (pairLegs_pairLegs φ.1))

/-- The sum of all ways of gluing does not depend on the names of the legs. -/
theorem glueMarked_relabelLegs (δ : R) (e : L ≃ L') (f : M ≃ M') (c : L' → X) (d : M' → X)
    (x : Space R L) (y : Space R M) :
    glueMarked R δ c d (Space.relabelLegs R e x) (Space.relabelLegs R f y) =
      glueMarked R δ (c ∘ e) (d ∘ f) x y := by
  classical
  simp only [glueMarked, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.comp_apply]
  refine (Fintype.sum_equiv ((Equiv.equivCongr e f).subtypeEquiv fun φ => ?_) _ _ fun φ => ?_).symm
  · simp [← e.forall_congr_right, Equiv.equivCongr]
  · have h : ∀ z, pairLegs (Equiv.equivCongr e f φ.1) (Equiv.sumCongr e f z) =
        Equiv.sumCongr e f (pairLegs φ.1 z) := by
      rintro (l | m) <;> simp [pairLegs, Equiv.equivCongr]
    rw [Space.union_relabelLegs, Equiv.subtypeEquiv_apply, Space.contract_relabelLegs R _
      (Equiv.sumCongr e f) (pairLegs_pairLegs φ.1) (pairLegs_pairLegs _) h,
      Space.relabelLegs_relabelLegs]
    exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- The **pairing** `⟨D₁, D₂⟩_X` of two uni-trivalent graphs with legs marked by `X`, as a bilinear
map on the combinations of such graphs modulo AS and IHX: the sum of all ways of gluing the legs of
`D₁` to the legs of `D₂`, every leg to one with the same mark. There may be many legs with one mark,
and each bijection of the legs that respects the marks gives one term; without such a bijection,
when the numbers of legs with some mark differ, the pairing is zero. The two edges that end at
glued legs become one edge, and no legs are left. Every circle without vertices that closes up is
removed and counts as the factor `δ`.

See more: bgrt-aarhus-integral-rational-2 p.2
See more: bgrt-aarhus-integral-rational-2 p.42
See more: bgrt-aarhus-integral-rational p.13
Convention: on finite combinations; `x` also stands for the dual mark `∂_x`; components without legs are allowed. The circles, kept in the source's `A°(∅)`, count as a scalar `δ`: `-2m` under its relation `O_m`, or the variable of a ring of polynomials, which keeps them. -/
def pairing (δ : R) : DiagramSpace R X →ₗ[R] DiagramSpace R X →ₗ[R] Space R Empty :=
  DiagramSpace.lift
    (fun _ _ _ c => (DiagramSpace.lift (fun _ _ _ d => (glueMarked R δ c d).flip)
      fun _ _ _ _ _ _ f d y => LinearMap.ext fun x => by
        have h := glueMarked_relabelLegs R δ (Equiv.refl _) f c d x y
        rwa [LMO.relabelLegs_refl] at h).flip)
    fun _ _ _ _ _ _ e c x => DiagramSpace.hom_ext fun _ _ _ _ E d => by
      have h := glueMarked_relabelLegs R δ e (Equiv.refl _) c d x (E.cls R)
      rw [LMO.relabelLegs_refl] at h
      simpa only [LinearMap.flip_apply, DiagramSpace.lift_of, Equiv.coe_refl, Function.comp_id]
        using h

/-- The pairing of combinations of graphs with named legs, in which the leg `l` of the first graphs
has the mark `c l` and the leg `m` of the second graphs has the mark `d m`. -/
theorem pairing_ofSpace (δ : R) (c : L → X) (d : M → X) (x : Space R L) (y : Space R M) :
    pairing R δ (DiagramSpace.ofSpace R c x) (DiagramSpace.ofSpace R d y) =
      glueMarked R δ c d x y := by
  refine LinearMap.congr_fun₂ (f := (pairing R δ).compl₁₂ (DiagramSpace.ofSpace R c)
    (DiagramSpace.ofSpace R d)) (Space.hom_ext fun n G => Space.hom_ext fun m H => ?_) x y
  rw [LinearMap.compl₁₂_apply, DiagramSpace.ofSpace_of, DiagramSpace.ofSpace_of, pairing,
    DiagramSpace.lift_of, LinearMap.flip_apply, DiagramSpace.lift_of, LinearMap.flip_apply,
    Diagram.cls_fin, Diagram.cls_fin]

end Marked

end Published2.LegPairing

end
