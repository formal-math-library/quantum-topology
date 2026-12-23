/-
The Birman–Craggs homomorphisms of the Torelli group.
-/
import Canon.Manifold3.Heegaard
import Canon.Manifold3.Regluing
import Canon.Manifold3.Rokhlin
import Canon.Surface.Basic
import Canon.Surface.TorelliGroup

/-!
# Birman–Craggs homomorphisms

A surface `S`, closed or with one boundary circle, is embedded in the Heegaard surface of a
splitting of the 3-sphere; a closed one is then the whole Heegaard surface.  A mapping
class of the Torelli group is extended by the identity to the Heegaard surface, the sphere is
cut along it and reglued, and the Rokhlin invariant of the homology sphere so obtained is taken.

## Main definitions

* `Surface.IsBirmanCraggsEmbedding g' H₁ H₂ e`: `e` embeds a closed surface, or one with one
  boundary circle, in the Heegaard surface of a splitting of the sphere.
* `Surface.IsBirmanCraggsValue o H₁ H₂ e φ c`: `c` is the Rokhlin invariant of a regluing by an
  extension of the mapping class `φ`.
* `Surface.IsBirmanCraggsHom o g' H₁ H₂ e β`: `β` is the homomorphism of this splitting and
  embedding.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Surface

/-- The pieces `H₁`, `H₂` are a Heegaard splitting of genus `g'` of the 3-sphere and `e` embeds
`S`, a closed surface or a compact surface with one boundary circle, in the surface `H₁ ∩ H₂`. -/
def IsBirmanCraggsEmbedding {S : Type*} [TopologicalSpace S] (g' : ℕ)
    (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
    ∃ g n, n ≤ 1 ∧ IsOfType S g n 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The residue `c` is the Rokhlin invariant of a smooth oriented manifold obtained from the
pieces `H₁`, `H₂` by regluing by a map `ψ` which is a representative `f` of `φ`, carried over by
`e`, on the image of `e` and the identity elsewhere. -/
def IsBirmanCraggsValue (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (φ : Mod o (∅ : Set S))
    (c : ZMod 2) : Prop :=
  ∃ (f : diffeoGroup o (∅ : Set S)) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) (N : Type)
    (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
    (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
    (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ ∧
    (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = e x →
      (ψ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = e ((f : S ≃ₜ S) x)) ∧
    (∀ y : ↥(H₁ ∩ H₂),
      (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ range e → ψ y = y) ∧
    Manifold3.IsRegluing H₁ H₂ ψ N ∧ Manifold3.IsRokhlinInvariantMod2 oN c

/-- The homomorphism `β` from the Torelli group of the surface `S`, closed or with one boundary
circle, to `ℤ/2` is the **Birman–Craggs homomorphism** of the Heegaard splitting `H₁`, `H₂` of the
3-sphere and of the embedding `e` of `S` in its surface `H₁ ∩ H₂`.  The value at a mapping class is
the Rokhlin invariant of a smooth oriented manifold obtained by regluing the two handlebodies by the
extension `ψ` by the identity of a representative `f`, carried over by `e`; and it is the only
residue so obtained.  The source only names Johnson's 2-torsion, so this is the standard notion
behind it.  That every class has a regluing with a residue, and only one, is part of the
existence of `β`, which is a theorem.

See more: hain-looijenga-mapping-class-groups p.22
Convention: standard notion, left to Johnson by the source: closed S embedded onto, one-boundary S into, a Heegaard surface; classes (fixed on ∂S) extended by identity; splitting, embedding topological; any smooth structure and orientation, harmless to the residue; one residue per class: existence is a theorem. -/
def IsBirmanCraggsHom (g' : ℕ)
    (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (e : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (β : torelliGroup o →* Multiplicative (ZMod 2)) : Prop :=
  IsBirmanCraggsEmbedding g' H₁ H₂ e ∧
    ∀ (φ : torelliGroup o) (c : ZMod 2),
      IsBirmanCraggsValue o H₁ H₂ e φ c ↔ Multiplicative.toAdd (β φ) = c

end Surface
