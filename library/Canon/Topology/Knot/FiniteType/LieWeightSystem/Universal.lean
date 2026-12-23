import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Canon.Algebra.Lie.Metrized.Casimir
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

noncomputable section

open scoped TensorProduct
open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1
local notation "ω" => (Sum.inl (Fin.mk 0 Nat.one_pos) :
  Fin (TangleSkeleton.circles 𝕎) ⊕ Fin (TangleSkeleton.arcs 𝕎))

namespace LinearChordDiagram

def firstEnds (D : LinearChordDiagram) : Finset ℕ :=
  (Finset.range (2 * D.degree)).filter fun p => p < D.pair p

def endpointPerm (D : LinearChordDiagram) : Equiv.Perm (Fin (2 * D.degree)) :=
  have hlt : ∀ p < 2 * D.degree, D.pair p < 2 * D.degree := fun p hp => by
    by_contra h
    have h1 := (D.pair_eq_self (D.pair p)).2 (by omega)
    rw [D.pair_pair] at h1
    exact absurd ((D.pair_eq_self p).1 h1.symm) (by omega)
  have hcard : D.firstEnds.card = D.degree := by
    have himg : (Finset.range (2 * D.degree)).filter (fun p => ¬ p < D.pair p) =
        D.firstEnds.image D.pair := by
      ext p
      simp only [firstEnds, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hp, h⟩
        have hne : D.pair p ≠ p := fun h' => by have := (D.pair_eq_self p).1 h'; omega
        exact ⟨D.pair p, ⟨hlt p hp, by rw [D.pair_pair]; omega⟩, D.pair_pair p⟩
      · rintro ⟨q, ⟨hq, h⟩, rfl⟩
        exact ⟨hlt q hq, by rw [D.pair_pair]; omega⟩
    have hinj : Set.InjOn D.pair D.firstEnds := fun a _ b _ h => by
      rw [← D.pair_pair a, h, D.pair_pair]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * D.degree))
      (fun p => p < D.pair p)
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_range] at this
    unfold firstEnds at this ⊢
    omega
  have he : ∀ i,
      D.firstEnds.orderEmbOfFin hcard i < D.pair (D.firstEnds.orderEmbOfFin hcard i) ∧
      D.firstEnds.orderEmbOfFin hcard i < 2 * D.degree := fun i => by
    have := D.firstEnds.orderEmbOfFin_mem hcard i
    simp only [firstEnds, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.2, this.1⟩
  have key : ∀ i j, D.firstEnds.orderEmbOfFin hcard i ≠
      D.pair (D.firstEnds.orderEmbOfFin hcard j) := fun i j hij => by
    have h1 := (he i).1
    have h2 := (he j).1
    rw [hij, D.pair_pair] at h1
    omega
  Equiv.ofBijective (fun k => if k.val % 2 = 0 then
      ⟨D.firstEnds.orderEmbOfFin hcard ⟨k.val / 2, by have := k.isLt; omega⟩, (he _).2⟩ else
      ⟨D.pair (D.firstEnds.orderEmbOfFin hcard ⟨k.val / 2, by have := k.isLt; omega⟩),
        hlt _ (he _).2⟩)
    (Finite.injective_iff_bijective.mp fun k k' h => by
      apply Fin.ext
      split_ifs at h
      · have := Fin.mk.inj_iff.mp ((D.firstEnds.orderEmbOfFin hcard).injective
          (congrArg Fin.val h))
        omega
      · exact absurd (congrArg Fin.val h) (key _ _)
      · exact absurd (congrArg Fin.val h).symm (key _ _)
      · have h' := congrArg D.pair (congrArg Fin.val h)
        simp only [D.pair_pair] at h'
        have := Fin.mk.inj_iff.mp ((D.firstEnds.orderEmbOfFin hcard).injective h')
        omega)

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

def casimirLieWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (D : LinearChordDiagram) : UniversalEnvelopingAlgebra K L :=
  let c : ⨂[K]^2 L := TensorPower.mulEquiv (n := 1) (m := 1) (TensorProduct.map
    (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap
    (PiTensorProduct.subsingletonEquiv 0).symm.toLinearMap (B.casimirTensor hB))
  let cn : ⨂[K]^(2 * D.degree) L := Nat.rec (motive := fun n => ⨂[K]^(2 * n) L)
    (PiTensorProduct.tprod K Fin.elim0)
    (fun k t => TensorPower.mulEquiv (n := 2 * k) (m := 2) (t ⊗ₜ c)) D.degree
  UniversalEnvelopingAlgebra.mkAlgHom K L (TensorPower.toTensorAlgebra
    (PiTensorProduct.reindex K (fun _ => L) D.endpointPerm cn))

def normalizedLieWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (V : Type*)
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (D : LinearChordDiagram) : K :=
  LinearMap.trace K V (UniversalEnvelopingAlgebra.lift K (LieModule.toEnd K L V)
    (casimirLieWeight B hB D)) / Module.finrank K V

end LinearChordDiagram

namespace JacobiDiagram

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]
  {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]

def stateVector (b : Module.Basis ι K L) (D : JacobiDiagram X Y) (f : D.ends → ι)
    (h : HalfEdge X Y) : L :=
  if hh : h ∈ D.ends then b (f ⟨h, hh⟩) else 0

def stateWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) (D : JacobiDiagram X Y) (f : D.ends → ι) : K :=
  let δ := b.equiv (B.dualBasis hB b) (Equiv.refl ι)
  let x := stateVector b D f
  (∏ e ∈ D.ends.image (fun h => s(h, D.pair h)),
      Sym2.lift ⟨fun h h' => B (δ (x h)) (δ (x h')), fun _ _ => hBs.eq _ _⟩ e) *
    ∏ v ∈ (D.ends.filter (·.isInner)).image
      (fun h : HalfEdge X Y => match h with | .inner v _ => v | _ => 0),
      -B ⁅x (.inner v 0), x (.inner v 1)⁆ (x (.inner v 2))

def footPositions (C : JacobiDiagram 𝕎 Empty) : Finset ℕ :=
  (C.ends.filter (·.isInner = false)).image
    (fun h : HalfEdge 𝕎 Empty => match h with | .foot _ t => t | _ => 0)

def lieTensor (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) (C : JacobiDiagram 𝕎 Empty) : ⨂[K]^C.footPositions.card L :=
  ∑ f : C.ends → ι, stateWeight B hB hBs b C f • PiTensorProduct.tprod K fun p =>
    stateVector b C f (.foot ω (C.footPositions.orderEmbOfFin rfl p))

def lieWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) (C : JacobiDiagram 𝕎 Empty) : UniversalEnvelopingAlgebra K L :=
  UniversalEnvelopingAlgebra.mkAlgHom K L
    (TensorPower.toTensorAlgebra (lieTensor B hB hBs b C))

def openLieWeight (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (b : Module.Basis ι K L) (O : JacobiDiagram (.twist 0) Unit) : SymmetricAlgebra K L :=
  ∑ f : O.ends → ι, stateWeight B hB hBs b O f •
    ∏ h ∈ O.ends.filter (·.isInner = false), SymmetricAlgebra.ι K L (stateVector b O f h)

end JacobiDiagram

section Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n K : Type*) [Fintype n] [DecidableEq n] [Field K]

def Matrix.generalizedCasimir (s : ℕ) [NeZero s] :
    UniversalEnvelopingAlgebra K (Matrix n n K) :=
  ∑ i : Fin s → n, (List.ofFn fun k =>
    UniversalEnvelopingAlgebra.ι K (Matrix.single (i k) (i (finRotate s k)) (1 : K))).prod

namespace LieAlgebra.SpecialLinear

abbrev sl2DiagH : sl (Fin 2) K := singleSubSingle 0 1 1

abbrev sl2E : sl (Fin 2) K := single 0 1 (by decide) 1

abbrev sl2F : sl (Fin 2) K := single 1 0 (by decide) 1

abbrev sl2TraceForm : LinearMap.BilinForm K (sl (Fin 2) K) :=
  LieModule.traceForm K (sl (Fin 2) K) (Fin 2 → K)

def sl2Casimir : UniversalEnvelopingAlgebra K (sl (Fin 2) K) :=
  (2 : K)⁻¹ • (UniversalEnvelopingAlgebra.ι K (sl2DiagH K) *
      UniversalEnvelopingAlgebra.ι K (sl2DiagH K)) +
    UniversalEnvelopingAlgebra.ι K (sl2E K) * UniversalEnvelopingAlgebra.ι K (sl2F K) +
    UniversalEnvelopingAlgebra.ι K (sl2F K) * UniversalEnvelopingAlgebra.ι K (sl2E K)

end LieAlgebra.SpecialLinear

end Matrix
