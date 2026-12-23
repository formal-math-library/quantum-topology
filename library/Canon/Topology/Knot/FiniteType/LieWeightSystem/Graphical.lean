import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Canon.Algebra.Lie.Metrized.Casimir
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Finset.Sort


noncomputable section

open scoped TensorProduct
open JacobiDiagram (HalfEdge)
open TensorProduct (add_tmul tmul_add smul_tmul' tmul_smul sub_tmul tmul_sub)

attribute [local instance 100] LieRing.ofAssociativeRing

structure LinearMap.BilinForm.IsLieMetric {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (B : LinearMap.BilinForm R L) : Prop where
  isSymm : B.IsSymm
  nondegenerate : B.Nondegenerate
  lieInvariant : B.lieInvariant L

/-- The free dashed ends of the diagram `D` have different labels, so that no isomorphism of
diagrams exchanges two of them. -/
def JacobiDiagram.HasDistinctEnds {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) : Prop :=
  ∀ y n n', .leg y n ∈ D.ends → .leg y n' ∈ D.ends → n = n'

/-- The diagrams of the graphical calculus of a Lie algebra `𝔤` and a representation `R`: dashed
lines, directed lines and circles, oriented vertices at which three dashed lines meet or one of them
ends on a directed line or circle, and free ends. A free dashed end has the mark `𝔤`, here `false`,
or `𝔤*`, here `true`, and a number, and no two ends of a diagram have the same mark and number: the
free ends can be told apart, like the factors of the tensor that belongs to the diagram. Every
directed line has a free end `R` and a free beginning `R*`. The directed lines and circles are
numbered, and the last entry counts the dashed circles without vertices.

See more: Bar-Natan, On the Vassiliev knot invariants, §2.4, pp. 13–14. -/
abbrev LieAlgebraicDiagram : Type :=
  Σ pq : ℕ × ℕ, {D : JacobiDiagram (.linesCircles pq.1 pq.2) (Bool × ℕ) //
    D.HasDistinctEnds} × ℕ

/-- The relations between the diagrams of the graphical calculus: isomorphic diagrams are equal, the
antisymmetry, IHX and STU relations hold, and the numbers of the directed circles do not matter. -/
inductive LieAlgebraicDiagram.Relator (R : Type*) [CommRing R] : (LieAlgebraicDiagram →₀ R) → Prop
  | diagram {pq : ℕ × ℕ} (n : ℕ) (r : {D : JacobiDiagram (.linesCircles pq.1 pq.2)
      (Bool × ℕ) // D.HasDistinctEnds} →₀ R) :
      JacobiDiagram.Relator R true (r.mapDomain Subtype.val) →
        Relator R (r.mapDomain fun D => ⟨pq, D, n⟩)
  | circles {pq : ℕ × ℕ} (n : ℕ) (π : Equiv.Perm (Fin pq.2)) {D D' : {D : JacobiDiagram
      (.linesCircles pq.1 pq.2) (Bool × ℕ) // D.HasDistinctEnds}} :
      D'.1 = D.1.mapComponents (π.sumCongr (Equiv.refl (Fin pq.1))) →
        Relator R (.single ⟨pq, D, n⟩ 1 - .single ⟨pq, D', n⟩ 1)

/-- The space `𝒜ᵃ` of the diagrams of the graphical calculus: their formal combinations modulo
antisymmetry of the vertices and the IHX and STU relations.

See more: Bar-Natan, On the Vassiliev knot invariants, §2.4, p. 14. -/
abbrev LieAlgebraicDiagramSpace (R : Type*) [CommRing R] : Type _ :=
  (LieAlgebraicDiagram →₀ R) ⧸ Submodule.span R {r | LieAlgebraicDiagram.Relator R r}

namespace LieModule

variable (K L V : Type*) [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
  [LieRingModule L V] [LieModule K L V]

def traceFunctional : UniversalEnvelopingAlgebra K L →ₗ[K] K :=
  LinearMap.trace K V ∘ₗ (UniversalEnvelopingAlgebra.lift K (toEnd K L V)).toLinearMap

def virtualTraceFunctional {κ : Type*} (W : κ → Type*) [∀ k, AddCommGroup (W k)]
    [∀ k, Module K (W k)] [∀ k, LieRingModule L (W k)] [∀ k, LieModule K L (W k)] (χ : κ →₀ ℤ) :
    UniversalEnvelopingAlgebra K L →ₗ[K] K :=
  χ.sum fun k n => (n : K) • traceFunctional K L (W k)

end LieModule

namespace JacobiDiagram

variable {K L ι Y : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  [DecidableEq Y] {X : TangleSkeleton}

def componentWord (D : JacobiDiagram X Y) (x : HalfEdge X Y → L) (j : Fin X.circles ⊕ Fin X.arcs) :
    UniversalEnvelopingAlgebra K L :=
  (((Finset.eraseNone (D.ends.image fun h => match h with
      | .foot j' t => if j' = j then some t else none
      | _ => none)).sort).reverse.map fun t => UniversalEnvelopingAlgebra.ι K (x (.foot j t))).prod

variable (B : LinearMap.BilinForm K L) (hB : B.IsLieMetric) (b : Module.Basis ι K L)
  (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] {p q : ℕ}

def graphicalTensor (φ : Fin q → UniversalEnvelopingAlgebra K L →ₗ[K] K)
    (D : JacobiDiagram (.linesCircles p q) Y) :
    (⨂[K] _ : D.ends.filter (· matches .leg ..), L) ⊗[K] (⨂[K] _ : Fin p, Module.End K V) :=
  ∑ f : D.ends → ι,
    let x : HalfEdge _ Y → L := fun h => if hh : h ∈ D.ends then b (f ⟨h, hh⟩) else 0
    let δ := b.equiv (B.dualBasis hB.nondegenerate b) (Equiv.refl ι)
    ((∏ e ∈ D.ends.image (fun h => s(h, D.pair h)),
        Sym2.lift ⟨fun h h' => B (δ (x h)) (δ (x h')), fun _ _ => hB.isSymm.eq _ _⟩ e) *
      (∏ v ∈ (D.ends.filter (·.isInner)).image (fun h => match h with | .inner v _ => v | _ => 0),
        B ⁅x (.inner v 0), x (.inner v 1)⁆ (x (.inner v 2))) *
      ∏ c, φ c (D.componentWord x (.inl c))) •
    (PiTensorProduct.tprod K (fun h => b (f ⟨h.1, (Finset.mem_filter.1 h.2).1⟩)) ⊗ₜ
      PiTensorProduct.tprod K fun a =>
        UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V) (D.componentWord x (.inr a)))

def lieRepTensor (D : JacobiDiagram (.linesCircles p q) Y) :
    (⨂[K] _ : D.ends.filter (· matches .leg ..), L) ⊗[K] (⨂[K] _ : Fin p, Module.End K V) :=
  graphicalTensor B hB b V (fun _ => LieModule.traceFunctional K L V) D

def virtualTensor {κ : Type*} (W : κ → Type*) [∀ k, AddCommGroup (W k)] [∀ k, Module K (W k)]
    [∀ k, LieRingModule L (W k)] [∀ k, LieModule K L (W k)] (χ : κ →₀ ℤ) (c : Fin q)
    (D : JacobiDiagram (.linesCircles p q) Y) :
    (⨂[K] _ : D.ends.filter (· matches .leg ..), L) ⊗[K] (⨂[K] _ : Fin p, Module.End K V) :=
  graphicalTensor B hB b V (Function.update (fun _ => LieModule.traceFunctional K L V) c
    (LieModule.virtualTraceFunctional K L W χ)) D

end JacobiDiagram

namespace LieAlgebra.Orthogonal

variable (N : ℕ) (K : Type*) [Field K]

abbrev traceMetric : LinearMap.BilinForm K (so (Fin N) K) :=
  LieModule.traceForm K (so (Fin N) K) (Fin N → K)

def rotationGenerator (i j : Fin N) : so (Fin N) K :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1, by
    rw [mem_so, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, neg_sub]⟩

def basicTensor (hB : (traceMetric N K).Nondegenerate) :
    Module.End K (Fin N → K) ⊗[K] Module.End K (Fin N → K) :=
  TensorProduct.map (LieModule.toEnd K (so (Fin N) K) (Fin N → K)).toLinearMap
    (LieModule.toEnd K (so (Fin N) K) (Fin N → K)).toLinearMap
    ((traceMetric N K).casimirTensor hB)

end LieAlgebra.Orthogonal

def LieModule.traceFormRatio {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] (B : LinearMap.BilinForm K L) (hB : B.IsLieMetric) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] :
    K :=
  LieModule.casimirNumber B hB.nondegenerate V / Module.finrank K L

namespace LieAlgebra

def adamsOperation (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ℕ → UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L
  | 0 => Algebra.linearMap K _ ∘ₗ (UniversalEnvelopingAlgebra.lift K (0 : L →ₗ⁅K⁆ K)).toLinearMap
  | q + 1 =>
    let ι := UniversalEnvelopingAlgebra.ι K (L := L)
    let Δ : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L :=
      { toFun := fun x => ι x ⊗ₜ 1 + 1 ⊗ₜ ι x
        map_add' := fun x y => by simp only [map_add, add_tmul, tmul_add]; abel
        map_smul' := fun r x => by simp only [map_smul, smul_add, smul_tmul', tmul_smul]; rfl
        map_lie' := fun {x y} => by
          simp only [LieHom.map_lie, Ring.lie_def, add_mul, mul_add, one_mul, mul_one,
            Algebra.TensorProduct.tmul_mul_tmul, sub_tmul, tmul_sub]; abel }
    LinearMap.mul' K _ ∘ₗ TensorProduct.map LinearMap.id (adamsOperation K L q) ∘ₗ
      (UniversalEnvelopingAlgebra.lift K Δ).toLinearMap

end LieAlgebra
