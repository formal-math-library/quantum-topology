/-
Tests for the quantum trace on the stated skein algebra.
-/
import Canon.QuantumTrace.ReducedTrace
import Canon.QuantumTrace.Trace.Sanity
import Canon.Skein.Splitting.Sanity
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.QuantumTrace.CuttingTrace
import Canon.QuantumTrace.TriangulationTrace
import Canon.Lemmas.QuantumTrace.BonahonWongEqLe
import Canon.Lemmas.QuantumTrace.TriangleTraceKernel
import Canon.Lemmas.FurtherTheory.StatedTraceProperties
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tests for the quantum trace on the stated skein algebra

The quantum trace of a triangulated surface is the homomorphism that the two cuts into the
faces, of the stated skein algebra and of the balanced Chekhov–Fock algebra, carry to the tensor
product of the quantum traces of the triangles.  The tests follow the three pieces of the
definition.

* The weights on the faces and the homomorphism `faceHom`: the weight of a face is read off the
  three sides of the face, the weights on all the faces determine the weight, `faceHom` sends a
  monomial to the tensor product of the monomials of the faces, it is injective, and for a
  triangle read on itself it is the identification of an algebra with its one-fold tensor power.
* The values on the corner arcs: in the ideal triangle there are arcs around every corner with
  all states, the prescription is consistent, the arc with states `(-, +)` goes to `0`, the
  other ones to monomials that are not `0`, and the zero function does not have the values.
* The parameter of the skein algebra: the values on the corner arcs satisfy the state exchange
  relation of the stated skein algebra with `q^(1/2) = r`, in the opposite algebra, exactly when
  `r = w⁻¹`, and without the opposite algebra exactly when `r = w`; the opposite of the
  Chekhov–Fock algebra multiplies monomials by the Weil–Petersson form of Korinman.
* The quantum trace: for a triangle read on itself it is a homomorphism with the values on the
  corner arcs, and nothing else; it sends two arcs, one stacked above the other, to the product
  of their values with the value of the lower arc first, and these products satisfy the state
  exchange relation; it gives a trivial arc with states `+` above `-` the value `w`; a quantum
  trace followed by an inner automorphism is not one; and there is no quantum trace for the
  reversed orientation.
* The square cut by a diagonal, a surface with two faces: an arc around a corner of one face,
  between two sides of the square, has one lift to the faces, and every quantum trace of the
  square sends it to the value of the quantum trace of the triangle, read on the edges of the
  square.
* The arc across the diagonal of the square, between two opposite sides: it is vertically
  transverse to the diagonal, it has two lifts to the faces, one for each state at the diagonal,
  and every quantum trace of the square sends it to the state sum `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus
  `[Z₀ Z₁ Z₃]` when both states are `+`.
* Existence and uniqueness: every smooth triangulated surface, read on a smooth ideal triangle,
  has exactly one quantum trace; for the ideal triangle and for the square cut by a diagonal it
  is the homomorphism with the values computed above.
* The survey's convention: its Weil–Petersson form, computed by the formula of its Definition
  3.3, is minus the edge form, so its balanced Chekhov–Fock algebra is the opposite of the
  library's; on every surface a quantum trace, read into that torus, is exactly an
  order-preserving morphism as in its Definition 3.10, and there is exactly one.
* The other forms of the trace: on tangles it is the trace of Theorem 11 of Bonahon and Wong,
  after `faceHom` it is Lê's cutting trace, and read from the other side it is
  `Skein.IsTriangulationQuantumTrace`.
* The properties of the sources: an arc that returns to its side has the value of Elementary
  Case (b); the state sums for gluing two surfaces and a surface to itself hold; for the
  triangle a tangle goes to a multiple of the monomial of its states, the trace is onto, and
  its kernel is the ideal of the bad arcs; the exponents in the value of a tangle agree modulo
  two.
* The side of the first state: with `0` on the states `(+, -)` in place of `(-, +)` there is no
  homomorphism on the triangle unless `w ^ 16 = 1`.
-/

namespace Skein.ReducedTraceSanity

open scoped Manifold ContDiff TensorProduct
open MulOpposite IsQuantumTrace QuantumTraceSanity Surface Surface.IdealTriangulation

universe u v t

/-! ### The weights on the faces -/

section FaceWeight

variable {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] {F E : Type*}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The weight on a face is read off its three sides.**  At the edge of the side `i` of the
triangle, the weight that `k` gives on the face `f` is the value of `k` at the edge on which
the side `i` of the face `f` lies. -/
theorem faceWeight_side (f : F) (k : balancedExponents lam.side) (i : Fin 3) :
    (IsStatedQuantumTrace.faceWeight lam τ f k : Fin 3 → ℤ) (τ.side () i) =
      (k : E → ℤ) (lam.side f i) :=
  congrArg (fun j => (k : E → ℤ) (lam.side f j))
    (Function.leftInverse_invFun (side_unit_injective τ) i)

/-- Every edge of a triangle with three edges is one of its sides. -/
theorem side_unit_surjective (τ : IdealTriangulation D Unit (Fin 3)) :
    Function.Surjective (τ.side ()) := fun e => by
  obtain ⟨_, k, h⟩ := τ.side_surjective e
  exact ⟨k, h⟩

/-- For a triangle read on itself, the weight on the face is the weight. -/
theorem faceWeight_self (k : balancedExponents τ.side) :
    IsStatedQuantumTrace.faceWeight τ τ () k = k := by
  refine Subtype.ext (funext fun e => ?_)
  obtain ⟨i, rfl⟩ := side_unit_surjective τ e
  exact faceWeight_side () k i

/-- **The weights on the faces determine the weight**: every edge is a side of some face. -/
theorem faceWeight_injective :
    Function.Injective fun (k : balancedExponents lam.side) (f : F) =>
      IsStatedQuantumTrace.faceWeight lam τ f k := by
  intro k l h
  refine Subtype.ext (funext fun e => ?_)
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  rw [← faceWeight_side (τ := τ) f k i, ← faceWeight_side (τ := τ) f l i]
  exact congrArg (fun g => ((g f : balancedExponents τ.side) : Fin 3 → ℤ) (τ.side () i)) h

/-- **The square cut by a diagonal.**  The edge `0` is the diagonal, the first triangle has the
sides `0, 1, 2` and the second one the sides `0, 3, 4`.  A balanced weight `(a, b, c, d, e)`
gives the weight `(a, b, c)` on the first triangle and `(a, d, e)` on the second one: the
exponent of the diagonal is used on both faces. -/
theorem faceWeight_square (k : balancedExponents GluingSanity.square.side) :
    (IsStatedQuantumTrace.faceWeight GluingSanity.square triangle 0 k : Fin 3 → ℤ) =
        ![(k : Fin 5 → ℤ) 0, (k : Fin 5 → ℤ) 1, (k : Fin 5 → ℤ) 2] ∧
      (IsStatedQuantumTrace.faceWeight GluingSanity.square triangle 1 k : Fin 3 → ℤ) =
        ![(k : Fin 5 → ℤ) 0, (k : Fin 5 → ℤ) 3, (k : Fin 5 → ℤ) 4] := by
  constructor <;> funext i <;> fin_cases i <;>
    exact faceWeight_side (lam := GluingSanity.square) (τ := triangle) _ k _

end FaceWeight

/-! ### The homomorphism into the tensor product over the faces -/

section FaceHom

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type*} [TopologicalSpace S]
  [TopologicalSpace D] {F E : Type*} [Fintype F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The values of `faceHom`.**  It sends the Weyl ordered monomial with balanced exponent `k`
to the tensor product, over the faces, of the Weyl ordered monomials whose exponents are the
weights of `k` on the faces. -/
theorem faceHom_monomial {k : E → ℤ} (hk : k ∈ balancedExponents lam.side) :
    IsStatedQuantumTrace.faceHom w lam τ
        ⟨ChekhovFock.monomial w lam.side k, ChekhovFock.monomial_mem_balanced w lam.side hk⟩ =
      PiTensorProduct.tprod R fun f =>
        (⟨ChekhovFock.monomial w τ.side (IsStatedQuantumTrace.faceWeight lam τ f ⟨k, hk⟩ :
            Fin 3 → ℤ),
          ChekhovFock.monomial_mem_balanced w τ.side
            (IsStatedQuantumTrace.faceWeight lam τ f ⟨k, hk⟩).2⟩ :
          ChekhovFock.balanced (R := R) w τ.side) := by
  have h : (⟨ChekhovFock.monomial w lam.side k,
      ChekhovFock.monomial_mem_balanced w lam.side hk⟩ :
        ChekhovFock.balanced (R := R) w lam.side) =
      QuantumTorus.latticeEquiv w (edgeForm lam.side) (balancedExponents lam.side)
        (QuantumTorus.e w _ ⟨k, hk⟩) := (latticeEquiv_e w lam.side ⟨k, hk⟩).symm
  rw [h]
  change QuantumTorus.lift _ _ _
    ((QuantumTorus.latticeEquiv w _ _).symm (QuantumTorus.latticeEquiv w _ _ _)) = _
  rw [AlgEquiv.symm_apply_apply, QuantumTorus.lift_e]

/-- The basis of the balanced Chekhov–Fock algebra formed by the balanced monomials. -/
noncomputable def balancedBasis (R : Type*) [CommRing R] (w : Rˣ) (side : F → Fin 3 → E) :
    Module.Basis (balancedExponents side) R (ChekhovFock.balanced (R := R) w side) :=
  (QuantumTorus.basis w _).map
    (QuantumTorus.latticeEquiv w (edgeForm side) (balancedExponents side)).toLinearEquiv

/-- The vectors of the basis of the balanced Chekhov–Fock algebra are the balanced monomials. -/
theorem balancedBasis_apply (w : Rˣ) (side : F → Fin 3 → E) (k : balancedExponents side) :
    balancedBasis R w side k =
      ⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side k.2⟩ :=
  ((Module.Basis.map_apply _ _ k).trans (congrArg _ (QuantumTorus.basis_apply k))).trans
    (latticeEquiv_e w side k)

/-- **`faceHom` is injective**: the balanced Chekhov–Fock algebra of the triangulation is a
subalgebra of the tensor product of those of its faces.  The monomials go to tensor products of
monomials, which are part of a basis, and different monomials to different ones. -/
theorem faceHom_injective :
    Function.Injective (IsStatedQuantumTrace.faceHom (R := R) w lam τ) := by
  classical
  let b := balancedBasis R w lam.side
  let c := Basis.piTensorProduct fun _ : F => balancedBasis R w τ.side
  have h : ∀ k, IsStatedQuantumTrace.faceHom w lam τ (b k) =
      c fun f => IsStatedQuantumTrace.faceWeight lam τ f k := by
    intro k
    rw [Basis.piTensorProduct_apply, balancedBasis_apply]
    exact (faceHom_monomial (w := w) (lam := lam) (τ := τ) k.2).trans
      (congrArg _ (funext fun f => (balancedBasis_apply w τ.side _).symm))
  have hlin : (c.repr : _ →ₗ[R] _) ∘ₗ (IsStatedQuantumTrace.faceHom w lam τ).toLinearMap =
      Finsupp.lmapDomain R R (fun (k : balancedExponents lam.side) (f : F) =>
        IsStatedQuantumTrace.faceWeight lam τ f k) ∘ₗ (b.repr : _ →ₗ[R] _) := by
    refine b.ext fun k => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      AlgHom.toLinearMap_apply, h, Module.Basis.repr_self, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  intro x y hxy
  apply b.repr.injective
  apply Finsupp.mapDomain_injective (faceWeight_injective (lam := lam) (τ := τ))
  have hx := LinearMap.congr_fun hlin x
  have hy := LinearMap.congr_fun hlin y
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    AlgHom.toLinearMap_apply, Finsupp.lmapDomain_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- **One triangle.**  For a triangle read on itself nothing is cut, and `faceHom` is the
identification of the balanced Chekhov–Fock algebra with its one-fold tensor power. -/
theorem faceHom_self (x : ChekhovFock.balanced (R := R) w τ.side) :
    IsStatedQuantumTrace.faceHom w τ τ x = PiTensorProduct.tprod R fun _ => x := by
  have h : (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Unit => ↥(ChekhovFock.balanced (R := R) w τ.side)) ()).toLinearMap ∘ₗ
      (IsStatedQuantumTrace.faceHom (R := R) w τ τ).toLinearMap = LinearMap.id := by
    refine (balancedBasis R w τ.side).ext fun k => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, balancedBasis_apply,
      faceHom_monomial, LinearMap.id_apply]
    exact (PiTensorProduct.subsingletonEquiv_apply_tprod (R := R) () _).trans
      (Subtype.ext (by rw [faceWeight_self]))
  apply (PiTensorProduct.subsingletonEquiv (R := R)
    (s := fun _ : Unit => ↥(ChekhovFock.balanced (R := R) w τ.side)) ()).injective
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod]
  exact LinearMap.congr_fun h x

end FaceHom

/-! ### The values on the corner arcs -/

section TriangleValues

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {τ : IdealTriangulation D Unit (Fin 3)}
  {t : StatedSurfaceTangle (𝓡∂ 2) D → ChekhovFock R w τ.side}
  {K : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ : D × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- **The values are those of Bonahon and Wong.**  A function has the values of the quantum
trace of the triangle on the corner arcs exactly when it gives every arc around a corner a value
that their Elementary Cases prescribe for it (`Skein.IsQuantumTrace.IsElementaryValue`). -/
theorem triangleValues_iff_isElementaryValue :
    IsStatedQuantumTrace.TriangleValues w τ t ↔
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ)
        (k : Fin 3), K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) → IsElementaryValue w τ () K (t K) := by
  constructor
  · intro ht K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    exact (isElementaryValue_corner_iff (side_unit_injective τ) hK h₁ h₂ _).2
      (ht K p₁ p₂ ε₁ ε₂ k hK h₁ h₂)
  · intro ht K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    exact (isElementaryValue_corner_iff (side_unit_injective τ) hK h₁ h₂ _).1
      (ht K p₁ p₂ ε₁ ε₂ k hK h₁ h₂)

open Classical in
/-- **The prescription is consistent**: some function on the stated tangles of the triangle has
the values of the quantum trace on the corner arcs.  An arc around a corner determines the
corner and its two states, whichever end it is read from. -/
theorem exists_triangleValues (w : Rˣ) (τ : IdealTriangulation D Unit (Fin 3)) :
    ∃ t : StatedSurfaceTangle (𝓡∂ 2) D → ChekhovFock R w τ.side,
      IsStatedQuantumTrace.TriangleValues w τ t := by
  refine ⟨fun K => if h : ∃ x, IsElementaryValue w τ () K x then h.choose else 0, ?_⟩
  intro K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
  have hx : ∃ x, IsElementaryValue w τ () K x :=
    ⟨_, (isElementaryValue_corner_iff (side_unit_injective τ) hK h₁ h₂ _).2 rfl⟩
  change (if h : ∃ x, IsElementaryValue w τ () K x then h.choose else 0) = _
  rw [dif_pos hx]
  exact (isElementaryValue_corner_iff (side_unit_injective τ) hK h₁ h₂ _).1 hx.choose_spec

/-- **The bad arc.**  An arc around a corner whose states are `-` on the side `k + 1` and `+`
on the side `k` has the value `0`. -/
theorem triangleValues_neg_pos (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) : t K = 0 :=
  (ht K p₁ p₂ _ _ k hK h₁ h₂).trans (cornerValue_neg_pos w τ.side () k)

/-- Over a nontrivial ring, an arc around a corner with other states than `(-, +)` has a value
that is not `0`. -/
theorem triangleValues_ne_zero [Nontrivial R] (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) : t K ≠ 0 := by
  rw [ht K p₁ p₂ ε₁ ε₂ k hK h₁ h₂]
  exact cornerValue_ne_zero w τ.side () k ε₁ ε₂ h

/-- **The states `(+, +)`.**  The arc around the corner opposite to the side `k + 2` with both
states `+` has the value `Z ^ k`, where the weight `k` is `0` on the edge of the side `k + 2`
and `1` on the two other edges. -/
theorem triangleValues_pos_pos (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    t K = ChekhovFock.monomial w τ.side fun e => if e = τ.side () (k + 2) then 0 else 1 := by
  classical
  rw [ht K p₁ p₂ 1 1 k hK h₁ h₂, cornerValue, if_neg (by decide), Units.val_one]
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨i, rfl⟩ := side_unit_surjective τ e
  have hs := side_unit_injective τ
  fin_cases k <;> fin_cases i <;> simp [hs.eq_iff]

/-- **The states `(-, -)`.**  The arc around the corner opposite to the side `k + 2` with both
states `-` has the value `Z ^ (-k)`, where the weight `k` is `0` on the edge of the side `k + 2`
and `1` on the two other edges. -/
theorem triangleValues_neg_neg (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    (hK : K.IsVerticalArc p₁ p₂ (-1) (-1)) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    t K = ChekhovFock.monomial w τ.side fun e => if e = τ.side () (k + 2) then 0 else -1 := by
  classical
  rw [ht K p₁ p₂ (-1) (-1) k hK h₁ h₂, cornerValue, if_neg (by decide), Units.val_neg,
    Units.val_one]
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨i, rfl⟩ := side_unit_surjective τ e
  have hs := side_unit_injective τ
  fin_cases k <;> fin_cases i <;> simp [hs.eq_iff]

/-- **The states `(+, -)`.**  The arc with the state `+` on the side `k + 1` and `-` on the side
`k` has the value `[Z₁ Z₂⁻¹]`, the Weyl ordered monomial with exponent `1` at the edge of the
side `k + 1`, `-1` at the edge of the side `k` and `0` at the third edge. -/
theorem triangleValues_pos_neg (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    (hK : K.IsVerticalArc p₁ p₂ 1 (-1)) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    t K = ChekhovFock.monomial w τ.side fun e =>
      if e = τ.side () (k + 1) then 1 else if e = τ.side () k then -1 else 0 := by
  classical
  rw [ht K p₁ p₂ 1 (-1) k hK h₁ h₂, cornerValue, if_neg (by decide), Units.val_neg,
    Units.val_one]
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨i, rfl⟩ := side_unit_surjective τ e
  have hs := side_unit_injective τ
  fin_cases k <;> fin_cases i <;> simp [hs.eq_iff]

/-- **Real examples.**  In the ideal triangle, for every corner and all states there is an arc
around the corner, from the middle of the side `k + 1` to the middle of the side `k`, and every
function with the values of the quantum trace of the triangle sends it to
`cornerValue w _ () k ε₁ ε₂`. -/
theorem exists_cornerArc_forall_triangleValues (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1 ∧
        ∀ t : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) →
            ChekhovFock R w triangle.side,
          IsStatedQuantumTrace.TriangleValues w triangle t →
            t K = cornerValue w triangle.side () k ε₁ ε₂ := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w k ε₁ ε₂
  exact ⟨K, p₁, p₂, hK, s₁, s₂, fun t ht =>
    ht K p₁ p₂ ε₁ ε₂ k hK s₁.mem_edgeSet s₂.mem_edgeSet⟩

/-- **Something that fails.**  Over a nontrivial ring the zero function does not have the values
of the quantum trace of the triangle on the corner arcs. -/
theorem not_triangleValues_zero [Nontrivial R] (w : Rˣ) :
    ¬ IsStatedQuantumTrace.TriangleValues w triangle
      (fun _ => (0 : ChekhovFock R w triangle.side)) := by
  intro ht
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w 0 1 1
  exact triangleValues_ne_zero ht hK s₁.mem_edgeSet s₂.mem_edgeSet (by decide) rfl

end TriangleValues

/-! ### The corner values and the state exchange relation -/

section StateExchange

variable {R : Type*} [CommRing R] {E : Type*}

open Classical in
/-- In a single triangle with three different edges, the edge form of a weight on the sides `s`
and `s + 2` and a weight on the sides `s + 1` and `s`. -/
theorem edgeForm_stateExchange (side : Unit → Fin 3 → E) (hside : Function.Injective (side ()))
    (s : Fin 3) (a b c d : ℤ) :
    Surface.edgeForm side (Pi.single (side () (s + 2 + 1)) a + Pi.single (side () (s + 2)) b)
      (Pi.single (side () (s + 1)) c + Pi.single (side () s) d) = b * c - a * c - b * d := by
  rw [Surface.edgeForm_apply, Fintype.sum_subsingleton _ (), Fin.sum_univ_three]
  fin_cases s <;> simp [hside.eq_iff] <;> ring

open Classical in
/-- The product of the value of an arc from the side `s` to the side `s + 2` and the value of an
arc from the side `s + 1` to the side `s`, neither with states `(-, +)`. -/
theorem cornerValue_mul_cornerValue_pred (w : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (s : Fin 3) {a b c d : ℤˣ}
    (h₁ : ¬ (a = -1 ∧ b = 1)) (h₂ : ¬ (c = -1 ∧ d = 1)) :
    cornerValue (R := R) w side () (s + 2) a b * cornerValue w side () s c d =
      ((w ^ ((b : ℤ) * c - a * c - b * d) : Rˣ) : R) •
        ChekhovFock.monomial w side (Pi.single (side () s) ((a : ℤ) + d) +
          (Pi.single (side () (s + 2)) (b : ℤ) + Pi.single (side () (s + 1)) (c : ℤ))) := by
  have e : s + 2 + 1 = s := by fin_cases s <;> rfl
  rw [cornerValue, if_neg h₁, cornerValue, if_neg h₂, ChekhovFock.monomial_mul_monomial,
    edgeForm_stateExchange side hside]
  congr 2
  rw [e, Pi.single_add]
  abel

open Classical in
/-- **The corner values respect the state exchange relation.**  In a triangle let the arc `A`
come from the side `s + 1`, with state `ε`, to the side `s`, and let the arc `B` go from the
side `s` to the side `s + 2`, with state `δ`; on the side `s` the end of `A` follows the end of
`B` in the direction of the boundary, so for `A` above `B` the two ends are in positive order.
The state exchange relation of the stated skein algebra at `q^(1/2) = w⁻¹` says that `A B` with
the states `-` on `A` and `+` on `B` at the side `s` is `w⁻⁴` times `A B` with the states `+`
on `A` and `-` on `B`, plus `w` times the arc `C` from the side `s + 2` to the side `s + 1`
that a cap in place of the two ends makes of them.  The values on the corner arcs satisfy this
relation in the opposite algebra, that is with the value of the lower arc `B` on the left. -/
theorem cornerValue_stateExchange (w : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (s : Fin 3) (ε δ : ℤˣ) :
    cornerValue (R := R) w side () (s + 2) 1 δ * cornerValue w side () s ε (-1) =
      ((w⁻¹ ^ 4 : Rˣ) : R) •
          (cornerValue w side () (s + 2) (-1) δ * cornerValue w side () s ε 1) +
        (w : R) • cornerValue w side () (s + 1) δ ε := by
  have e : s + 1 + 1 = s + 2 := by fin_cases s <;> rfl
  rw [cornerValue_mul_cornerValue_pred w side hside s (fun h => absurd h.1 (by decide))
    (fun h => absurd h.2 (by decide))]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [cornerValue_neg_pos, zero_mul, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num
  · rw [cornerValue_mul_cornerValue_pred w side hside s (by decide) (by decide),
      cornerValue_neg_pos, smul_zero, add_zero, smul_smul]
    norm_num
    rw [pow_succ _ 3, mul_assoc, Units.inv_mul, mul_one]
  · rw [cornerValue_neg_pos, zero_mul, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num
  · rw [cornerValue_neg_pos, mul_zero, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num

/-- **The quantum torus of the survey is the opposite algebra.**  Korinman multiplies monomials by
`[a] [b] = w ^ (a, b) • [a + b]`, where `(a, b)` is the Weil–Petersson form: with the sides
`0, 1, 2` of every face counterclockwise, the passage from the side `k` to the side `k + 1` counts
`+1` and the passage back `-1`.  In the Chekhov–Fock algebra the monomials obey this law with
the factors exchanged, so a homomorphism on the survey's stated skein algebra to the survey's
torus is one on the opposite algebra to the Chekhov–Fock algebra. -/
theorem monomial_mul_monomial_op {F : Type*} [Fintype F] (w : Rˣ) (side : F → Fin 3 → E)
    (a b : E → ℤ) :
    op (ChekhovFock.monomial (R := R) w side a) * op (ChekhovFock.monomial w side b) =
      ((w ^ (∑ f, ∑ k : Fin 3,
          (a (side f k) * b (side f (k + 1)) - a (side f (k + 1)) * b (side f k))) : Rˣ) : R) •
        op (ChekhovFock.monomial w side (a + b)) := by
  rw [← op_mul, ChekhovFock.monomial_mul_monomial, Surface.edgeForm_apply, op_smul, add_comm b a]
  congr 3
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
  ring

open Classical in
/-- **The parameter of the skein algebra is forced.**  The values on the corner arcs at the
Chekhov–Fock parameter `w` satisfy, in the opposite algebra, the state exchange relation
`T₁ = r⁴ T₂ + r⁻¹ T₃` of the stated skein algebra with `q^(1/2) = r` exactly when `r = w⁻¹`.
So the stated skein algebra of the quantum trace is the one with `q^(1/2) = w⁻¹`, that is
`q = w⁻²`; the one with `q^(1/2) = w` fits only when `w² = 1`. -/
theorem cornerValue_stateExchange_iff (w r : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) :
    (∀ (s : Fin 3) (ε δ : ℤˣ),
      cornerValue (R := R) w side () (s + 2) 1 δ * cornerValue w side () s ε (-1) =
        ((r ^ 4 : Rˣ) : R) •
            (cornerValue w side () (s + 2) (-1) δ * cornerValue w side () s ε 1) +
          ((r⁻¹ : Rˣ) : R) • cornerValue w side () (s + 1) δ ε) ↔ r = w⁻¹ := by
  constructor
  · intro h
    have h1 := h 0 (-1) 1
    rw [cornerValue_stateExchange w side hside, cornerValue_neg_pos, zero_mul, smul_zero,
      smul_zero, cornerValue, if_neg (by decide)] at h1
    have h4 := congrArg (fun x => QuantumTorus.coeff _ _ x
      (Pi.single (side () (0 + 1 + 1)) ((1 : ℤˣ) : ℤ) +
        Pi.single (side () (0 + 1)) ((-1 : ℤˣ) : ℤ))) h1
    simp only [ChekhovFock.monomial_eq_e, map_smul, QuantumTorus.coeff_e, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add] at h4
    exact inv_eq_iff_eq_inv.1 (Units.ext h4.symm)
  · rintro rfl s ε δ
    rw [inv_inv]
    exact cornerValue_stateExchange w side hside s ε δ

open Classical in
/-- The product of the two values of `cornerValue_mul_cornerValue_pred` in the other order. -/
theorem cornerValue_mul_cornerValue_pred_swap (w : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (s : Fin 3) {a b c d : ℤˣ}
    (h₁ : ¬ (a = -1 ∧ b = 1)) (h₂ : ¬ (c = -1 ∧ d = 1)) :
    cornerValue (R := R) w side () s c d * cornerValue w side () (s + 2) a b =
      ((w ^ (-((b : ℤ) * c - a * c - b * d)) : Rˣ) : R) •
        ChekhovFock.monomial w side (Pi.single (side () s) ((a : ℤ) + d) +
          (Pi.single (side () (s + 2)) (b : ℤ) + Pi.single (side () (s + 1)) (c : ℤ))) := by
  have e : s + 2 + 1 = s := by fin_cases s <;> rfl
  rw [cornerValue, if_neg h₂, cornerValue, if_neg h₁, ChekhovFock.monomial_mul_monomial,
    Surface.edgeForm_antisymm, edgeForm_stateExchange side hside]
  congr 2
  rw [e, Pi.single_add]
  abel

open Classical in
/-- **The other order of the heights.**  With the two values multiplied in the other order, the
value of the arc `A` on the left, as for `B` above `A`, the values on the corner arcs satisfy
the state exchange relation with the inverse coefficients `w⁴` and `w⁻¹`. -/
theorem cornerValue_stateExchange_swap (w : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (s : Fin 3) (ε δ : ℤˣ) :
    cornerValue (R := R) w side () s ε (-1) * cornerValue w side () (s + 2) 1 δ =
      ((w ^ 4 : Rˣ) : R) •
          (cornerValue w side () s ε 1 * cornerValue w side () (s + 2) (-1) δ) +
        ((w⁻¹ : Rˣ) : R) • cornerValue w side () (s + 1) δ ε := by
  have e : s + 1 + 1 = s + 2 := by fin_cases s <;> rfl
  rw [cornerValue_mul_cornerValue_pred_swap w side hside s (fun h => absurd h.1 (by decide))
    (fun h => absurd h.2 (by decide))]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [cornerValue_neg_pos, mul_zero, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num
  · rw [cornerValue_mul_cornerValue_pred_swap w side hside s (by decide) (by decide),
      cornerValue_neg_pos, smul_zero, add_zero, smul_smul]
    norm_num
    rw [pow_succ _ 3, mul_assoc, Units.mul_inv, mul_one]
  · rw [cornerValue_neg_pos, zero_mul, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num
  · rw [cornerValue_neg_pos, zero_mul, smul_zero, zero_add, cornerValue, if_neg (by decide), e]
    norm_num

open Classical in
/-- **The opposite algebra goes with the inverse parameter.**  With the two values multiplied in
the other order, the value of the upper arc on the left, the values on the corner arcs satisfy
the state exchange relation `T₁ = r⁴ T₂ + r⁻¹ T₃` exactly when `r = w`.  So for `w² ≠ 1` they
do not respect the relation of the stated skein algebra at `q^(1/2) = w⁻¹` without the opposite
algebra, nor that of the stated skein algebra at `q^(1/2) = w` with it. -/
theorem cornerValue_stateExchange_swap_iff (w r : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) :
    (∀ (s : Fin 3) (ε δ : ℤˣ),
      cornerValue (R := R) w side () s ε (-1) * cornerValue w side () (s + 2) 1 δ =
        ((r ^ 4 : Rˣ) : R) •
            (cornerValue w side () s ε 1 * cornerValue w side () (s + 2) (-1) δ) +
          ((r⁻¹ : Rˣ) : R) • cornerValue w side () (s + 1) δ ε) ↔ r = w := by
  constructor
  · intro h
    have h1 := h 0 (-1) 1
    rw [cornerValue_stateExchange_swap w side hside, cornerValue_neg_pos, zero_mul, smul_zero,
      smul_zero, cornerValue, if_neg (by decide)] at h1
    have h4 := congrArg (fun x => QuantumTorus.coeff _ _ x
      (Pi.single (side () (0 + 1 + 1)) ((1 : ℤˣ) : ℤ) +
        Pi.single (side () (0 + 1)) ((-1 : ℤˣ) : ℤ))) h1
    simp only [ChekhovFock.monomial_eq_e, map_smul, QuantumTorus.coeff_e, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add] at h4
    exact (inv_injective (Units.ext h4)).symm
  · rintro rfl s ε δ
    exact cornerValue_stateExchange_swap r side hside s ε δ

variable {w : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {τ : IdealTriangulation D Unit (Fin 3)}
  {t : StatedSurfaceTangle (𝓡∂ 2) D → ChekhovFock R w τ.side}

/-- **The values respect the state exchange relation.**  Let `t` have the values of the quantum
trace of the triangle on the corner arcs.  Let `A` and `A'` be arcs from the side `s + 1`, with
state `ε`, to the side `s`, with the states `-` and `+`; let `B` and `B'` be arcs from the side
`s`, with the states `+` and `-`, to the side `s + 2`, with state `δ`; and let `C` be an arc
from the side `s + 2`, with state `δ`, to the side `s + 1`, with state `ε`.  Then
`t B * t A = w⁻⁴ (t B' * t A') + w t C`: the state exchange relation at `q^(1/2) = w⁻¹` for
`A` above `B`, read in the opposite algebra. -/
theorem triangleValues_stateExchange (ht : IsStatedQuantumTrace.TriangleValues w τ t)
    {s : Fin 3} {ε δ : ℤˣ} {A A' B B' C : StatedSurfaceTangle (𝓡∂ 2) D}
    {a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' c₁ c₂ : D × ℝ}
    (hA : A.IsVerticalArc a₁ a₂ ε (-1)) (ha₁ : a₁.1 ∈ τ.edgeSet (τ.side () (s + 1)))
    (ha₂ : a₂.1 ∈ τ.edgeSet (τ.side () s)) (hA' : A'.IsVerticalArc a₁' a₂' ε 1)
    (ha₁' : a₁'.1 ∈ τ.edgeSet (τ.side () (s + 1))) (ha₂' : a₂'.1 ∈ τ.edgeSet (τ.side () s))
    (hB : B.IsVerticalArc b₁ b₂ 1 δ) (hb₁ : b₁.1 ∈ τ.edgeSet (τ.side () s))
    (hb₂ : b₂.1 ∈ τ.edgeSet (τ.side () (s + 2))) (hB' : B'.IsVerticalArc b₁' b₂' (-1) δ)
    (hb₁' : b₁'.1 ∈ τ.edgeSet (τ.side () s)) (hb₂' : b₂'.1 ∈ τ.edgeSet (τ.side () (s + 2)))
    (hC : C.IsVerticalArc c₁ c₂ δ ε) (hc₁ : c₁.1 ∈ τ.edgeSet (τ.side () (s + 2)))
    (hc₂ : c₂.1 ∈ τ.edgeSet (τ.side () (s + 1))) :
    t B * t A = ((w⁻¹ ^ 4 : Rˣ) : R) • (t B' * t A') + (w : R) • t C := by
  have e : s + 2 + 1 = s := by fin_cases s <;> rfl
  have e' : s + 1 + 1 = s + 2 := by fin_cases s <;> rfl
  rw [ht A a₁ a₂ ε (-1) s hA ha₁ ha₂, ht A' a₁' a₂' ε 1 s hA' ha₁' ha₂',
    ht B b₁ b₂ 1 δ (s + 2) hB (by rwa [e]) hb₂, ht B' b₁' b₂' (-1) δ (s + 2) hB' (by rwa [e]) hb₂',
    ht C c₁ c₂ δ ε (s + 1) hC (by rwa [e']) hc₂]
  exact cornerValue_stateExchange w τ.side (side_unit_injective τ) s ε δ

end StateExchange

/-! ### The quantum trace of one triangle -/

section Triangle

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
  {K : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ : D × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3}

/-- **One triangle.**  For an ideal triangle read on itself nothing is cut: the quantum trace is
a homomorphism from the stated skein algebra of the triangle to its balanced Chekhov–Fock
algebra with the values of the quantum trace of the triangle on the corner arcs, the triangle
being smooth and positively oriented; and every such homomorphism is the quantum trace. -/
theorem isStatedQuantumTrace_self_iff :
    IsStatedQuantumTrace w o' τ τ TrS ↔ τ.IsSmooth (𝓡∂ 2) o' ∧
      IsStatedQuantumTrace.TriangleValues w τ
        fun K => (TrS (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) := by
  constructor
  · rintro ⟨ρ, trT, hρ, hval, hcomm⟩
    refine ⟨hρ.1, ?_⟩
    have hρ' := (SplittingSanity.isTriangularDecomposition_self_iff hρ.1 ρ).1 hρ
    have key : ∀ x, TrS (op x) = trT (op x) := by
      intro x
      have h := hcomm x
      rw [faceHom_self, hρ', PiTensorProduct.singleAlgHom_apply, SplittingSanity.mulSingle_unit,
        PiTensorProduct.map_tprod] at h
      have h' := congrArg (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Unit => ↥(ChekhovFock.balanced (R := R) w τ.side)) ()) h
      rwa [PiTensorProduct.subsingletonEquiv_apply_tprod,
        PiTensorProduct.subsingletonEquiv_apply_tprod] at h'
    intro K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    exact (congrArg Subtype.val (key _)).trans (hval K p₁ p₂ ε₁ ε₂ k hK h₁ h₂)
  · rintro ⟨hs, hval⟩
    refine ⟨PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : Unit => StatedSkein o' R w⁻¹) (), TrS,
      (SplittingSanity.isTriangularDecomposition_self_iff hs _).2 rfl, hval, fun x => ?_⟩
    rw [faceHom_self, PiTensorProduct.singleAlgHom_apply, SplittingSanity.mulSingle_unit,
      PiTensorProduct.map_tprod]
    rfl

/-- **The value of an arc around a corner.**  The quantum trace of an ideal triangle sends the
class of a vertical arc from a point of the side `k + 1`, with state `ε₁`, to a point of the
side `k`, with state `ε₂`, to `cornerValue w _ () k ε₁ ε₂`. -/
theorem trS_corner (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (TrS (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) =
      cornerValue w τ.side () k ε₁ ε₂ :=
  (isStatedQuantumTrace_self_iff.1 hTrS).2 K p₁ p₂ ε₁ ε₂ k hK h₁ h₂

/-- **The bad arcs are in the kernel.**  The quantum trace of an ideal triangle sends to `0` the
class of an arc around a corner whose states are `-` on the side `k + 1` and `+` on the side
`k`. -/
theorem trS_corner_neg_pos (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) : TrS (op (StatedSkein.mk o' R w⁻¹ K)) = 0 :=
  Subtype.ext ((trS_corner hTrS hK h₁ h₂).trans (cornerValue_neg_pos w τ.side () k))

/-- Over a nontrivial ring, the quantum trace of an ideal triangle does not send to `0` the
class of an arc around a corner with other states than `(-, +)`: such an arc is not `0` in the
stated skein algebra. -/
theorem trS_corner_ne_zero [Nontrivial R] (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    TrS (op (StatedSkein.mk o' R w⁻¹ K)) ≠ 0 ∧ StatedSkein.mk o' R w⁻¹ K ≠ 0 := by
  have h1 : TrS (op (StatedSkein.mk o' R w⁻¹ K)) ≠ 0 := fun e =>
    cornerValue_ne_zero w τ.side () k ε₁ ε₂ h
      ((trS_corner hTrS hK h₁ h₂).symm.trans (congrArg Subtype.val e))
  exact ⟨h1, fun e => h1 (by rw [e, op_zero, map_zero])⟩

/-- **The triangulations are smooth.**  A quantum trace is attached to smooth triangulations of
the surface and of the triangle whose faces are positively oriented. -/
theorem isSmooth_of_isStatedQuantumTrace {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F]
    {lam : IdealTriangulation S F E}
    {Tr : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}
    (hTr : IsStatedQuantumTrace w o' lam τ Tr) :
    lam.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' := by
  obtain ⟨ρ, trT, hρ, -⟩ := hTr
  exact ⟨hρ.1, hρ.2.1⟩

/-- **The orientation matters.**  For the reversed orientation of the surface there is no
quantum trace: the faces of the triangulation are then negatively oriented. -/
theorem not_isStatedQuantumTrace_neg {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F] [Nonempty F]
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (TrN : (StatedSkein (-o) R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)) :
    ¬ IsStatedQuantumTrace w o' lam τ TrN :=
  fun hTr => IdealTriangulationSmoothSanity.not_isSmooth_neg h
    (isSmooth_of_isStatedQuantumTrace hTr).1

end Triangle

/-! ### The ideal triangle with its charts -/

section Concrete

variable {R : Type*} [CommRing R]

/-- **A real arc around a corner with its value.**  In the thickened ideal triangle there is,
for every `k` and all states `ε₁`, `ε₂`, a stated arc `K` from the middle of the side `k + 1` to
the middle of the side `k` such that every quantum trace of the triangle sends the class of `K`
to `cornerValue w _ () k ε₁ ε₂`. -/
theorem exists_cornerArc_forall_trS (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (∃ p₁ p₂, K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1) ∧
      ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
          ↥(ChekhovFock.balanced w triangle.side),
        IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS →
          (TrS (op (StatedSkein.mk _ R w⁻¹ K)) : ChekhovFock R w triangle.side) =
            cornerValue w triangle.side () k ε₁ ε₂ := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w k ε₁ ε₂
  exact ⟨K, ⟨p₁, p₂, hK, s₁, s₂⟩, fun TrS hTrS =>
    trS_corner hTrS hK s₁.mem_edgeSet s₂.mem_edgeSet⟩

/-- The triangle with its charts has no quantum trace for the orientation opposite to that of
its charts. -/
theorem not_isStatedQuantumTrace_triangle_neg (w : Rˣ)
    (TrN : (StatedSkein (-IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
      ↥(ChekhovFock.balanced w triangle.side)) :
    ¬ IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrN :=
  not_isStatedQuantumTrace_neg triangle_isSmooth TrN

end Concrete

/-! ### Two arcs, one above the other: the order of a product -/

section Stack

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
  {K₁ K₂ : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ q₁ q₂ : D × ℝ} {ε₁ ε₂ δ₁ δ₂ : ℤˣ} {k l : Fin 3}

/-- **The order of a product.**  Let `K₁` and `K₂` be arcs around corners of an ideal triangle.
The quantum trace of the triangle sends the class of `K₁` stacked above `K₂`, which is the
product of the classes of `K₁` and `K₂` in the stated skein algebra, to the product of the
value of the lower arc `K₂`, on the left, and the value of the upper arc `K₁`, on the right. -/
theorem trS_stack_corner (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    (hK₁ : K₁.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (hK₂ : K₂.IsVerticalArc q₁ q₂ δ₁ δ₂)
    (h₃ : q₁.1 ∈ τ.edgeSet (τ.side () (l + 1))) (h₄ : q₂.1 ∈ τ.edgeSet (τ.side () l)) :
    (TrS (op (StatedSkein.mk o' R w⁻¹ (K₁.stack K₂))) : ChekhovFock R w τ.side) =
      cornerValue w τ.side () l δ₁ δ₂ * cornerValue w τ.side () k ε₁ ε₂ := by
  rw [← StatedSkein.mk_mul_mk, op_mul, map_mul]
  exact congrArg₂ (· * ·) (trS_corner hTrS hK₂ h₃ h₄) (trS_corner hTrS hK₁ h₁ h₂)

/-- **A real example: two corner arcs, one above the other.**  In the thickened ideal triangle
there are a vertical arc `K₁` from the side `1` to the side `0` and a vertical arc `K₂` from the
side `2` to the side `1`, with all states `+`, such that every quantum trace of the triangle
sends `K₁` stacked above `K₂` to `w [Z₀ Z₁² Z₂]`: the product `[Z₂ Z₁] [Z₁ Z₀]` of the values
of the two arcs, the value of the lower arc first. -/
theorem exists_trS_stack_corner (w : Rˣ) :
    ∃ (K₁ K₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ q₁ q₂ : IdealRealization triangleSide × ℝ),
      K₁.IsVerticalArc p₁ p₂ 1 1 ∧ p₁.1 ∈ triangle.edgeSet 1 ∧ p₂.1 ∈ triangle.edgeSet 0 ∧
        K₂.IsVerticalArc q₁ q₂ 1 1 ∧ q₁.1 ∈ triangle.edgeSet 2 ∧ q₂.1 ∈ triangle.edgeSet 1 ∧
        ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
            ↥(ChekhovFock.balanced w triangle.side),
          IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS →
            (TrS (op (StatedSkein.mk _ R w⁻¹ (K₁.stack K₂))) : ChekhovFock R w triangle.side) =
              (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
  obtain ⟨K₁, p₁, p₂, hK₁, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w 0 1 1
  obtain ⟨K₂, q₁, q₂, hK₂, s₃, s₄, -⟩ := exists_isElementaryValue_corner (R := R) w 1 1 1
  have h₁ : p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) := s₁.mem_edgeSet
  have h₂ : p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := s₂.mem_edgeSet
  have h₃ : q₁.1 ∈ triangle.edgeSet (triangle.side () (1 + 1)) := s₃.mem_edgeSet
  have h₄ : q₂.1 ∈ triangle.edgeSet (triangle.side () 1) := s₄.mem_edgeSet
  refine ⟨K₁, K₂, p₁, p₂, q₁, q₂, hK₁, h₁, h₂, hK₂, h₃, h₄, fun TrS hTrS => ?_⟩
  rw [trS_stack_corner hTrS hK₁ h₁ h₂ hK₂ h₃ h₄]
  exact (cornerValue_mul_cornerValue_succ w).1

/-- **The two orders of the heights give different values.**  For the same kind of arcs, `K₁`
from the side `1` to the side `0` and `K₂` from the side `2` to the side `1` with all states
`+`, every quantum trace of the triangle sends `K₂` stacked above `K₁` to `w⁻¹ [Z₀ Z₁² Z₂]`,
the product `[Z₁ Z₀] [Z₂ Z₁]`, and not to `w [Z₀ Z₁² Z₂]` as for `K₁` above `K₂`. -/
theorem exists_trS_stack_corner_swap (w : Rˣ) :
    ∃ (K₁ K₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ q₁ q₂ : IdealRealization triangleSide × ℝ),
      K₁.IsVerticalArc p₁ p₂ 1 1 ∧ p₁.1 ∈ triangle.edgeSet 1 ∧ p₂.1 ∈ triangle.edgeSet 0 ∧
        K₂.IsVerticalArc q₁ q₂ 1 1 ∧ q₁.1 ∈ triangle.edgeSet 2 ∧ q₂.1 ∈ triangle.edgeSet 1 ∧
        ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
            ↥(ChekhovFock.balanced w triangle.side),
          IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS →
            (TrS (op (StatedSkein.mk _ R w⁻¹ (K₂.stack K₁))) : ChekhovFock R w triangle.side) =
              ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
  obtain ⟨K₁, p₁, p₂, hK₁, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w 0 1 1
  obtain ⟨K₂, q₁, q₂, hK₂, s₃, s₄, -⟩ := exists_isElementaryValue_corner (R := R) w 1 1 1
  have h₁ : p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) := s₁.mem_edgeSet
  have h₂ : p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := s₂.mem_edgeSet
  have h₃ : q₁.1 ∈ triangle.edgeSet (triangle.side () (1 + 1)) := s₃.mem_edgeSet
  have h₄ : q₂.1 ∈ triangle.edgeSet (triangle.side () 1) := s₄.mem_edgeSet
  refine ⟨K₁, K₂, p₁, p₂, q₁, q₂, hK₁, h₁, h₂, hK₂, h₃, h₄, fun TrS hTrS => ?_⟩
  rw [trS_stack_corner hTrS hK₂ h₃ h₄ hK₁ h₁ h₂]
  exact (cornerValue_mul_cornerValue_succ w).2

/-- **The quantum trace of a triangle respects the state exchange relation.**  Let `A` and `A'`
be arcs of an ideal triangle from the side `s + 1`, with state `ε`, to the side `s`, with the
states `-` and `+`; let `B` and `B'` be arcs from the side `s`, with the states `+` and `-`, to
the side `s + 2`, with state `δ`; and let `C` be an arc from the side `s + 2`, with state `δ`,
to the side `s + 1`, with state `ε`.  The quantum trace of the triangle sends `A` stacked above
`B` to `w⁻⁴` times its value on `A'` stacked above `B'` plus `w` times its value on `C`.  When
the ends on the side `s` are consecutive and `C` is made of `A` and `B` by a cap, this is what
the state exchange relation asks (`trS_stateExchange`); for the stated skein algebra at
`q^(1/2) = w` the relation would ask for the coefficients `w⁴` and `w⁻¹`
(`cornerValue_stateExchange_iff`). -/
theorem trS_stack_corner_stateExchange (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    {s : Fin 3} {ε δ : ℤˣ} {A A' B B' C : StatedSurfaceTangle (𝓡∂ 2) D}
    {a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' c₁ c₂ : D × ℝ}
    (hA : A.IsVerticalArc a₁ a₂ ε (-1)) (ha₁ : a₁.1 ∈ τ.edgeSet (τ.side () (s + 1)))
    (ha₂ : a₂.1 ∈ τ.edgeSet (τ.side () s)) (hA' : A'.IsVerticalArc a₁' a₂' ε 1)
    (ha₁' : a₁'.1 ∈ τ.edgeSet (τ.side () (s + 1))) (ha₂' : a₂'.1 ∈ τ.edgeSet (τ.side () s))
    (hB : B.IsVerticalArc b₁ b₂ 1 δ) (hb₁ : b₁.1 ∈ τ.edgeSet (τ.side () s))
    (hb₂ : b₂.1 ∈ τ.edgeSet (τ.side () (s + 2))) (hB' : B'.IsVerticalArc b₁' b₂' (-1) δ)
    (hb₁' : b₁'.1 ∈ τ.edgeSet (τ.side () s)) (hb₂' : b₂'.1 ∈ τ.edgeSet (τ.side () (s + 2)))
    (hC : C.IsVerticalArc c₁ c₂ δ ε) (hc₁ : c₁.1 ∈ τ.edgeSet (τ.side () (s + 2)))
    (hc₂ : c₂.1 ∈ τ.edgeSet (τ.side () (s + 1))) :
    (TrS (op (StatedSkein.mk o' R w⁻¹ (A.stack B))) : ChekhovFock R w τ.side) =
      ((w⁻¹ ^ 4 : Rˣ) : R) •
          (TrS (op (StatedSkein.mk o' R w⁻¹ (A'.stack B'))) : ChekhovFock R w τ.side) +
        (w : R) • (TrS (op (StatedSkein.mk o' R w⁻¹ C)) : ChekhovFock R w τ.side) := by
  have e : s + 2 + 1 = s := by fin_cases s <;> rfl
  have e' : s + 1 + 1 = s + 2 := by fin_cases s <;> rfl
  rw [trS_stack_corner hTrS hA ha₁ ha₂ hB (by rwa [e]) hb₂,
    trS_stack_corner hTrS hA' ha₁' ha₂' hB' (by rwa [e]) hb₂',
    trS_corner hTrS hC (by rwa [e']) hc₂]
  exact cornerValue_stateExchange w τ.side (side_unit_injective τ) s ε δ

/-- **Real arcs for the state exchange relation.**  In the thickened ideal triangle there are,
for every side `s` and all states `ε`, `δ`, arcs `A`, `A'`, `B`, `B'`, `C` between the middles of
the sides as in `trS_stack_corner_stateExchange`, and every quantum trace of the triangle sends
`A` stacked above `B` to `w⁻⁴` times its value on `A'` stacked above `B'` plus `w` times its
value on `C`. -/
theorem exists_trS_stack_corner_stateExchange (w : Rˣ) (s : Fin 3) (ε δ : ℤˣ) :
    ∃ A A' B B' C : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (∃ a₁ a₂, A.IsVerticalArc a₁ a₂ ε (-1) ∧ triangle.IsSidePoint () (s + 1) (1 / 2) a₁.1 ∧
        triangle.IsSidePoint () s (1 / 2) a₂.1) ∧
      (∃ a₁ a₂, A'.IsVerticalArc a₁ a₂ ε 1 ∧ triangle.IsSidePoint () (s + 1) (1 / 2) a₁.1 ∧
        triangle.IsSidePoint () s (1 / 2) a₂.1) ∧
      (∃ b₁ b₂, B.IsVerticalArc b₁ b₂ 1 δ ∧ triangle.IsSidePoint () s (1 / 2) b₁.1 ∧
        triangle.IsSidePoint () (s + 2) (1 / 2) b₂.1) ∧
      (∃ b₁ b₂, B'.IsVerticalArc b₁ b₂ (-1) δ ∧ triangle.IsSidePoint () s (1 / 2) b₁.1 ∧
        triangle.IsSidePoint () (s + 2) (1 / 2) b₂.1) ∧
      (∃ c₁ c₂, C.IsVerticalArc c₁ c₂ δ ε ∧ triangle.IsSidePoint () (s + 2) (1 / 2) c₁.1 ∧
        triangle.IsSidePoint () (s + 1) (1 / 2) c₂.1) ∧
      ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
          ↥(ChekhovFock.balanced w triangle.side),
        IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS →
          (TrS (op (StatedSkein.mk _ R w⁻¹ (A.stack B))) : ChekhovFock R w triangle.side) =
            ((w⁻¹ ^ 4 : Rˣ) : R) •
                (TrS (op (StatedSkein.mk _ R w⁻¹ (A'.stack B'))) :
                  ChekhovFock R w triangle.side) +
              (w : R) • (TrS (op (StatedSkein.mk _ R w⁻¹ C)) : ChekhovFock R w triangle.side) := by
  have e : s + 2 + 1 = s := by fin_cases s <;> rfl
  have e' : s + 1 + 1 = s + 2 := by fin_cases s <;> rfl
  obtain ⟨A, a₁, a₂, hA, ha₁, ha₂, -⟩ := exists_isElementaryValue_corner (R := R) w s ε (-1)
  obtain ⟨A', a₁', a₂', hA', ha₁', ha₂', -⟩ := exists_isElementaryValue_corner (R := R) w s ε 1
  obtain ⟨B, b₁, b₂, hB, hb₁, hb₂, -⟩ := exists_isElementaryValue_corner (R := R) w (s + 2) 1 δ
  obtain ⟨B', b₁', b₂', hB', hb₁', hb₂', -⟩ :=
    exists_isElementaryValue_corner (R := R) w (s + 2) (-1) δ
  obtain ⟨C, c₁, c₂, hC, hc₁, hc₂, -⟩ := exists_isElementaryValue_corner (R := R) w (s + 1) δ ε
  rw [e] at hb₁ hb₁'
  rw [e'] at hc₁
  exact ⟨A, A', B, B', C, ⟨a₁, a₂, hA, ha₁, ha₂⟩, ⟨a₁', a₂', hA', ha₁', ha₂'⟩,
    ⟨b₁, b₂, hB, hb₁, hb₂⟩, ⟨b₁', b₂', hB', hb₁', hb₂'⟩, ⟨c₁, c₂, hC, hc₁, hc₂⟩,
    fun TrS hTrS => trS_stack_corner_stateExchange hTrS hA ha₁.mem_edgeSet ha₂.mem_edgeSet hA'
      ha₁'.mem_edgeSet ha₂'.mem_edgeSet hB hb₁.mem_edgeSet hb₂.mem_edgeSet hB' hb₁'.mem_edgeSet
      hb₂'.mem_edgeSet hC hc₁.mem_edgeSet hc₂.mem_edgeSet⟩

/-- **The parameter and the order of the product are forced.**  In the thickened ideal triangle
take the arcs of the state exchange relation at the side `0` with the outer states `-` on the
side `1` and `+` on the side `2`: `A`, `A'` from the side `1` to the side `0`, `B`, `B'` from
the side `0` to the side `2`, and `C` from the side `2` to the side `1`.  For every quantum trace
of the triangle at the Chekhov–Fock parameter `w` and every unit `r`, the values on `A` stacked
above `B`, on `A'` stacked above `B'` and on `C` satisfy the state exchange relation
`T₁ = r⁴ T₂ + r⁻¹ T₃` exactly when `r = w⁻¹`; with the heights exchanged, `B` above `A` and `B'`
above `A'`, they satisfy it exactly when `r = w`. -/
theorem exists_trS_stateExchange_iff (w : Rˣ) :
    ∃ A A' B B' C : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (∃ a₁ a₂, A.IsVerticalArc a₁ a₂ (-1) (-1) ∧ triangle.IsSidePoint () 1 (1 / 2) a₁.1 ∧
        triangle.IsSidePoint () 0 (1 / 2) a₂.1) ∧
      (∃ a₁ a₂, A'.IsVerticalArc a₁ a₂ (-1) 1 ∧ triangle.IsSidePoint () 1 (1 / 2) a₁.1 ∧
        triangle.IsSidePoint () 0 (1 / 2) a₂.1) ∧
      (∃ b₁ b₂, B.IsVerticalArc b₁ b₂ 1 1 ∧ triangle.IsSidePoint () 0 (1 / 2) b₁.1 ∧
        triangle.IsSidePoint () 2 (1 / 2) b₂.1) ∧
      (∃ b₁ b₂, B'.IsVerticalArc b₁ b₂ (-1) 1 ∧ triangle.IsSidePoint () 0 (1 / 2) b₁.1 ∧
        triangle.IsSidePoint () 2 (1 / 2) b₂.1) ∧
      (∃ c₁ c₂, C.IsVerticalArc c₁ c₂ 1 (-1) ∧ triangle.IsSidePoint () 2 (1 / 2) c₁.1 ∧
        triangle.IsSidePoint () 1 (1 / 2) c₂.1) ∧
      ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
          ↥(ChekhovFock.balanced w triangle.side),
        IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS → ∀ r : Rˣ,
          ((TrS (op (StatedSkein.mk _ R w⁻¹ (A.stack B))) : ChekhovFock R w triangle.side) =
              ((r ^ 4 : Rˣ) : R) •
                  (TrS (op (StatedSkein.mk _ R w⁻¹ (A'.stack B'))) :
                    ChekhovFock R w triangle.side) +
                ((r⁻¹ : Rˣ) : R) •
                  (TrS (op (StatedSkein.mk _ R w⁻¹ C)) : ChekhovFock R w triangle.side) ↔
            r = w⁻¹) ∧
          ((TrS (op (StatedSkein.mk _ R w⁻¹ (B.stack A))) : ChekhovFock R w triangle.side) =
              ((r ^ 4 : Rˣ) : R) •
                  (TrS (op (StatedSkein.mk _ R w⁻¹ (B'.stack A'))) :
                    ChekhovFock R w triangle.side) +
                ((r⁻¹ : Rˣ) : R) •
                  (TrS (op (StatedSkein.mk _ R w⁻¹ C)) : ChekhovFock R w triangle.side) ↔
            r = w) := by
  classical
  obtain ⟨A, a₁, a₂, hA, ha₁, ha₂, -⟩ := exists_isElementaryValue_corner (R := R) w 0 (-1) (-1)
  obtain ⟨A', a₁', a₂', hA', ha₁', ha₂', -⟩ :=
    exists_isElementaryValue_corner (R := R) w 0 (-1) 1
  obtain ⟨B, b₁, b₂, hB, hb₁, hb₂, -⟩ := exists_isElementaryValue_corner (R := R) w 2 1 1
  obtain ⟨B', b₁', b₂', hB', hb₁', hb₂', -⟩ :=
    exists_isElementaryValue_corner (R := R) w 2 (-1) 1
  obtain ⟨C, c₁, c₂, hC, hc₁, hc₂, -⟩ := exists_isElementaryValue_corner (R := R) w 1 1 (-1)
  refine ⟨A, A', B, B', C, ⟨a₁, a₂, hA, ha₁, ha₂⟩, ⟨a₁', a₂', hA', ha₁', ha₂'⟩,
    ⟨b₁, b₂, hB, hb₁, hb₂⟩, ⟨b₁', b₂', hB', hb₁', hb₂'⟩, ⟨c₁, c₂, hC, hc₁, hc₂⟩,
    fun TrS hTrS r => ?_⟩
  have key := cornerValue_stateExchange (R := R) w triangle.side injective_triangle_side 0 (-1) 1
  have key' := cornerValue_stateExchange_swap (R := R) w triangle.side injective_triangle_side
    0 (-1) 1
  simp only [cornerValue_neg_pos, zero_mul, smul_zero, zero_add] at key key'
  obtain ⟨x, hx⟩ : ∃ x, cornerValue (R := R) w triangle.side () 1 1 (-1) =
      ChekhovFock.monomial w triangle.side x := ⟨_, by rw [cornerValue, if_neg (by decide)]⟩
  have hm : ∀ a b : Rˣ, (a : R) • cornerValue (R := R) w triangle.side () 1 1 (-1) =
      (b : R) • cornerValue w triangle.side () 1 1 (-1) ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rw [hx] at h
    have h4 := congrArg (fun y => QuantumTorus.coeff _ _ y x) h
    simp only [ChekhovFock.monomial_eq_e, map_smul, QuantumTorus.coeff_e, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one] at h4
    exact Units.ext h4
  have vC := trS_corner (k := 1) hTrS hC hc₁.mem_edgeSet hc₂.mem_edgeSet
  constructor
  · rw [trS_stack_corner (k := 0) (l := 2) hTrS hA ha₁.mem_edgeSet ha₂.mem_edgeSet hB
        hb₁.mem_edgeSet hb₂.mem_edgeSet,
      trS_stack_corner (k := 0) (l := 2) hTrS hA' ha₁'.mem_edgeSet ha₂'.mem_edgeSet hB'
        hb₁'.mem_edgeSet hb₂'.mem_edgeSet, vC, key, cornerValue_neg_pos, zero_mul, smul_zero,
      zero_add, hm]
    exact ⟨fun h => inv_eq_iff_eq_inv.1 h.symm, fun h => by rw [h, inv_inv]⟩
  · rw [trS_stack_corner (k := 2) (l := 0) hTrS hB hb₁.mem_edgeSet hb₂.mem_edgeSet hA
        ha₁.mem_edgeSet ha₂.mem_edgeSet,
      trS_stack_corner (k := 2) (l := 0) hTrS hB' hb₁'.mem_edgeSet hb₂'.mem_edgeSet hA'
        ha₁'.mem_edgeSet ha₂'.mem_edgeSet, vC, key', cornerValue_neg_pos, zero_mul, smul_zero,
      zero_add, hm]
    exact ⟨fun h => (inv_injective h).symm, fun h => by rw [h]⟩

end Stack

/-! ### The relations of the stated skein algebra -/

section Relations

variable {R : Type*} [CommRing R] {w : Rˣ} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F]
  {lam : IdealTriangulation S F E}
  (Tr : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))
  {T T' T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) S}

/-- **The parameter of the skein algebra: a trivial arc.**  A quantum trace at the Chekhov–Fock
parameter `w` is a homomorphism on the stated skein algebra with `q^(1/2) = w⁻¹`.  So it, as
every such homomorphism, gives a trivial arc at the boundary whose higher end has the state `+`
and whose lower end has the state `-`, the ends being consecutive and in positive order, the
value `w`; on the stated skein algebra with `q^(1/2) = w` the value would be `w⁻¹`. -/
theorem trS_trivialArc (h : StatedTangle.IsTrivialArcUnion o 1 (-1) T T') :
    Tr (op (StatedSkein.mk o R w⁻¹ T')) = (w : R) • Tr (op (StatedSkein.mk o R w⁻¹ T)) := by
  rw [StatedSkein.mk_trivialArc h, inv_inv, op_smul, map_smul]

/-- A quantum trace, as every homomorphism on the stated skein algebra, sends to `0` a stated
tangle with a trivial arc at the boundary both of whose ends have the same state. -/
theorem trS_trivialArc_eq_zero (h : StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
    StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') :
    Tr (op (StatedSkein.mk o R w⁻¹ T')) = 0 := by
  rw [StatedSkein.mk_trivialArc_eq_zero h, op_zero, map_zero]

/-- **The state exchange relation at `q^(1/2) = w⁻¹`.**  For two consecutive ends in positive
order, let `T₁` have the state `-` on the higher and `+` on the lower end, `T₂` the two states
exchanged and `T₃` a cap in place of the two strands.  A quantum trace at the Chekhov–Fock
parameter `w`, as every homomorphism on the stated skein algebra with `q^(1/2) = w⁻¹`, sends
`T₁` to `w⁻⁴` times its value on `T₂` plus `w` times its value on `T₃`. -/
theorem trS_stateExchange (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    Tr (op (StatedSkein.mk o R w⁻¹ T₁)) =
      ((w⁻¹ ^ 4 : Rˣ) : R) • Tr (op (StatedSkein.mk o R w⁻¹ T₂)) +
        (w : R) • Tr (op (StatedSkein.mk o R w⁻¹ T₃)) := by
  rw [StatedSkein.mk_stateExchange h, inv_inv, op_add, op_smul, op_smul, map_add, map_smul,
    map_smul]

end Relations

/-! ### The square: a surface with two faces -/

section Square

open Surface.IdealRealization
open GluingSanity (squareSide square)

/-- The square cut by its diagonal is two copies of the ideal triangle glued along the side `0`
of each: the faces `0` and `1` of the square, with the edges `0, 1, 2` and `0, 3, 4`. -/
def squareCut : Gluing triangle triangle square where
  edge₁ := 0
  edge₂ := 0
  faceMap₁ := fun _ => 0
  faceMap₂ := fun _ => 1
  edgeMap₁ := ![0, 1, 2]
  edgeMap₂ := ![0, 3, 4]
  map₁ := IdealRealization.map (fun _ => 0) (by decide) ![0, 1, 2] (by decide)
  map₂ := IdealRealization.map (fun _ => 1) (by decide) ![0, 3, 4] (by decide)
  isBoundaryEdge₁ := by unfold IsBoundaryEdge ExistsUnique; decide
  isBoundaryEdge₂ := by unfold IsBoundaryEdge ExistsUnique; decide
  faceMap_bijective := by decide
  side_faceMap₁ := by decide
  side_faceMap₂ := by decide
  edgeMap₁_injective := by decide
  edgeMap₂_injective := by decide
  edgeMap_eq_iff := by decide
  map₁_faceMap := fun _ _ => rfl
  map₂_faceMap := fun _ _ => rfl

/-- The characteristic maps of the two faces of the square, read on the ideal triangle. -/
def squareFace : Fin 2 → IdealRealization triangleSide → IdealRealization squareSide :=
  ![squareCut.map₁, squareCut.map₂]

/-- The two maps are the characteristic maps of the faces of the square. -/
theorem isFaceMapFamily_squareFace : square.IsFaceMapFamily triangle squareFace := by
  intro f x
  fin_cases f
  · exact squareCut.map₁_faceMap () x
  · exact squareCut.map₂_faceMap () x

/-- No side of the ideal triangle is glued to another side. -/
theorem isBoundarySide_triangleSide (k : Fin 3) : IsBoundarySide triangleSide () k :=
  isBoundarySide_of_injective (fun _ _ _ h => h) () k

/-- The arc of the thickened ideal triangle around the corner between the sides `2` and `1`,
from the middle of the side `2`, at the height `0` with state `ε₁`, to the middle of the side
`1`, at the height `1` with state `ε₂`. -/
noncomputable def cornerArc (ε₁ ε₂ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 1) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 0) (h₁ := 1) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε₁ ε₂

/-- The corner arc of the triangle is a vertical arc from a point of the side `2` to a point of
the side `1`. -/
theorem cornerArc_isVerticalArc (ε₁ ε₂ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, (cornerArc ε₁ ε₂).IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (1 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 1) := by
  have h : (cornerArc ε₁ ε₂).IsVerticalArc _ _ ε₁ ε₂ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε₁ ε₂
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, h,
    (triangle.isSidePoint_faceMap_sideAt () (1 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 1 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- **The lifts of an arc that does not meet the diagonal.**  When the square is cut into its
two faces, the corner arc of the square, which lies in the face `0`, has exactly one lift: the
corner arc of the triangle, with the same states, for the face `0`, and the empty tangle for the
face `1`. -/
theorem isFaceLift_squareCornerArc_iff (ε₁ ε₂ : ℤˣ)
    (K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) :
    StatedTangle.IsFaceLift squareFace (squareCornerArc ε₁ ε₂) K₀ ↔
      K₀ = ![cornerArc ε₁ ε₂, StatedTangle.empty (𝓡∂ 2) _ ℤˣ] := by
  have key : StatedTangle.IsGluing squareCut.map₁ squareCut.map₂ (squareCornerArc ε₁ ε₂)
      (K₀ 0) (K₀ 1) ↔ K₀ 0 = cornerArc ε₁ ε₂ ∧ K₀ 1 = StatedTangle.empty (𝓡∂ 2) _ ℤˣ :=
    isGluing_faceArc_iff (side₁ := triangleSide) (side₂ := triangleSide) (side := squareSide)
      (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2]) (ψ₂ := ![0, 3, 4]) (f₁ := ())
      (by decide) (by decide) (by decide) (by decide) squareCut.boundaryGluing (by decide)
      (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
        (isBoundarySide_square _ (by decide))) (by norm_num) _ _ ε₁ ε₂ (K₀ 0) (K₀ 1)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨e0, e1⟩ := key.1 ⟨squareCut.boundaryGluing, h1 0, h1 1, h2 0, h2 1,
      fun l p₁ p₂ hp hh => h3 0 1 l p₁ p₂ hp hh⟩
    funext f
    fin_cases f
    · exact e0
    · exact e1
  · rintro rfl
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key.2 ⟨rfl, rfl⟩
    have hj₁ : Function.Injective squareCut.map₁ := h0.1.injective
    have hj₂ : Function.Injective squareCut.map₂ := h0.2.1.injective
    refine ⟨fun f => ?_, fun f => ?_, fun f g l p q hpq hh => ?_⟩
    · fin_cases f
      · exact h1
      · exact h2
    · fin_cases f
      · exact h3
      · exact h4
    · fin_cases f <;> fin_cases g
      · rw [show p = q from Prod.ext (hj₁ hpq) hh]
      · exact h5 l p q hpq hh
      · exact (h5 l q p hpq.symm hh.symm).symm
      · rw [show p = q from Prod.ext (hj₂ hpq) hh]

/-- The diagonal is the only interior edge of the square. -/
theorem square_edgeSet_eq_of_not_isBoundaryEdge (e : {e : Fin 5 // ¬ square.IsBoundaryEdge e}) :
    square.edgeSet e.1 = square.edgeSet 0 := by
  rw [show e.1 = 0 from
    not_not.1 fun hne => e.2 ((GluingSanity.square_isBoundaryEdge_iff e.1).2 hne)]

/-- The corner arc of the square does not pass over the diagonal, so it is vertically transverse
to the interior edges of the square, of which the diagonal is the only one. -/
theorem squareCornerArc_isJointlyVerticallyTransverse (ε₁ ε₂ : ℤˣ) :
    (squareCornerArc ε₁ ε₂).IsJointlyVerticallyTransverse
      fun e : {e : Fin 5 // ¬ square.IsBoundaryEdge e} => square.edgeSet e := by
  refine StatedTangle.IsVerticallyTransverse.isJointlyVerticallyTransverse
    (SplittingSanity.isVerticallyTransverse_of_forall_notMem _ _ fun p hp hc => ?_)
    square_edgeSet_eq_of_not_isBoundaryEdge
  have hB := hp
  rw [squareCornerArc, arcTangle_verticalBand_bands (by norm_num)] at hB
  obtain ⟨t, ht, hpt, -⟩ := hB
  have hd : p.1 ∈ squareCut.map₂ '' triangle.edgeSet 0 := by
    rw [squareCut.image_edgeSet₂]
    exact hc
  obtain ⟨z, -, hz⟩ := hd
  exact (isFaceArc_cornerPath (isBoundarySide_square _ (by decide))
    (isBoundarySide_square _ (by decide))).map_ne_faceCurve (side₁ := triangleSide)
    (φ := fun _ => 1) (ψ := ![0, 3, 4]) Fact.out (by decide) (by decide) (by decide) ht z
    (hz.trans hpt)

variable {R : Type*} [CommRing R] {w : Rˣ}
  {TrS : (StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
    ↥(ChekhovFock.balanced w square.side)}

/-- **The square commutes on an arc that lies in one face.**  The state sum of the corner arc of
the square has one term, so a quantum trace of the square sends it, after the embedding in the
tensor product of the balanced Chekhov–Fock algebras of the two faces, to the tensor product of
the value of the quantum trace of the triangle on this arc, in the face `0`, and of `1`, the
value of the empty tangle, in the face `1`. -/
theorem faceHom_trS_squareCornerArc
    (hTrS : IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS)
    (ε₁ ε₂ : ℤˣ) :
    IsStatedQuantumTrace.faceHom w square triangle
        (TrS (op (StatedSkein.mk _ R w⁻¹ (squareCornerArc ε₁ ε₂)))) =
      PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 1 ε₁ ε₂,
        QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 1 ε₁ ε₂⟩ :
          ChekhovFock.balanced (R := R) w triangle.side), 1] := by
  classical
  obtain ⟨ρ, trT, hρ, hval, hcomm⟩ := hTrS
  have hlift := (SplittingSanity.isTriangularDecomposition_iff_of_isFaceMapFamily
    isFaceMapFamily_squareFace hρ.1 hρ.2.1 ρ).1 hρ (squareCornerArc ε₁ ε₂)
    (squareCornerArc_isJointlyVerticallyTransverse ε₁ ε₂)
  have hsum := finsum_eq_single
    (fun K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) =>
      ∑ᶠ _ : StatedTangle.IsFaceLift squareFace (squareCornerArc ε₁ ε₂) K₀,
        PiTensorProduct.tprod R fun f => StatedSkein.mk IdealRealization.orientation R w⁻¹ (K₀ f))
    ![cornerArc ε₁ ε₂, StatedTangle.empty (𝓡∂ 2) _ ℤˣ] fun K₀ hne =>
      (finsum_eq_dif _).trans
        (dif_neg fun h => hne ((isFaceLift_squareCornerArc_iff ε₁ ε₂ K₀).1 h))
  rw [finsum_eq_dif, dif_pos ((isFaceLift_squareCornerArc_iff ε₁ ε₂ _).2 rfl)] at hsum
  replace hlift := hlift.trans hsum
  rw [hcomm, hlift, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun f => ?_)
  obtain ⟨p₁, p₂, hK, h₁, h₂⟩ := cornerArc_isVerticalArc ε₁ ε₂
  fin_cases f
  · exact Subtype.ext (hval (cornerArc ε₁ ε₂) p₁ p₂ ε₁ ε₂ 1 hK h₁ h₂)
  · change trT (op (StatedSkein.mk _ R w⁻¹ (StatedTangle.empty (𝓡∂ 2) _ ℤˣ))) = 1
    rw [← StatedSkein.one_def, op_one, map_one]

/-- **The quantum trace is local.**  Every quantum trace of the square sends the arc around the
corner of its face `0` between the edges `2` and `1`, two sides of the square, with the state
`ε₁` on the edge `2` and `ε₂` on the edge `1`, to the value of the quantum trace of the triangle
on this arc, read on the five edges of the square: the Weyl ordered monomial `[Z₂ ^ ε₁ Z₁ ^ ε₂]`,
or `0` for the states `(-, +)`.  The square is not a triangle: the value comes through the
triangular decomposition and the embedding `faceHom`. -/
theorem trS_squareCornerArc
    (hTrS : IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS)
    (ε₁ ε₂ : ℤˣ) :
    (TrS (op (StatedSkein.mk _ R w⁻¹ (squareCornerArc ε₁ ε₂))) : ChekhovFock R w square.side) =
      if ε₁ = -1 ∧ ε₂ = 1 then 0
      else ChekhovFock.monomial w square.side ![0, (ε₂ : ℤ), (ε₁ : ℤ), 0, 0] := by
  have key := faceHom_trS_squareCornerArc hTrS ε₁ ε₂
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · have h0 : PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 1 ε₁ ε₂,
        QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 1 ε₁ ε₂⟩ :
          ChekhovFock.balanced (R := R) w triangle.side), 1] = 0 :=
      (PiTensorProduct.tprod R).map_coord_zero 0 (Subtype.ext (if_pos h))
    rw [h0, ← map_zero (IsStatedQuantumTrace.faceHom w square triangle)] at key
    rw [congrArg Subtype.val (faceHom_injective key), if_pos h]
    rfl
  · have hk : (![0, (ε₂ : ℤ), ε₁, 0, 0] : Fin 5 → ℤ) ∈ balancedExponents square.side := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> exact fun f => by fin_cases f <;> decide
    have e : PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 1 ε₁ ε₂,
        QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 1 ε₁ ε₂⟩ :
          ChekhovFock.balanced (R := R) w triangle.side), 1] =
        IsStatedQuantumTrace.faceHom w square triangle
          ⟨ChekhovFock.monomial w square.side ![0, (ε₂ : ℤ), ε₁, 0, 0],
            ChekhovFock.monomial_mem_balanced w _ hk⟩ := by
      rw [faceHom_monomial hk]
      refine congrArg _ (funext (Fin.forall_fin_two.2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩))
      · change cornerValue w triangle.side () 1 ε₁ ε₂ = ChekhovFock.monomial w triangle.side _
        rw [(faceWeight_square ⟨_, hk⟩).1, cornerValue, if_neg h]
        refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> simp [triangle, triangleSide]
      · change (1 : ChekhovFock R w triangle.side) = ChekhovFock.monomial w triangle.side _
        rw [(faceWeight_square ⟨_, hk⟩).2, ← ChekhovFock.monomial_zero]
        refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> rfl
    rw [e] at key
    rw [congrArg Subtype.val (faceHom_injective key), if_neg h]

/-- **A real arc of the square with its value.**  In the thickened square, for all states `ε₁`,
`ε₂` there is a vertical arc from a point of the edge `2`, with state `ε₁`, to a point of the
edge `1`, with state `ε₂`, that every quantum trace of the square sends to `[Z₂ ^ ε₁ Z₁ ^ ε₂]`,
the monomial with these exponents on the edges `2` and `1` of the five edges of the square, or
to `0` for the states `(-, +)`. -/
theorem exists_squareArc_forall_trS (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide))
      (p₁ p₂ : IdealRealization squareSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ p₁.1 ∈ square.edgeSet 2 ∧ p₂.1 ∈ square.edgeSet 1 ∧
        ∀ TrS : (StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
            ↥(ChekhovFock.balanced w square.side),
          IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS →
            (TrS (op (StatedSkein.mk _ R w⁻¹ K)) : ChekhovFock R w square.side) =
              if ε₁ = -1 ∧ ε₂ = 1 then 0
              else ChekhovFock.monomial w square.side ![0, (ε₂ : ℤ), (ε₁ : ℤ), 0, 0] :=
  ⟨squareCornerArc ε₁ ε₂, _, _, squareCornerArc_isVerticalArc ε₁ ε₂,
    (square.isSidePoint_faceMap_sideAt 0 2 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    (square.isSidePoint_faceMap_sideAt 0 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    fun _ hTrS => trS_squareCornerArc hTrS ε₁ ε₂⟩

end Square

/-! ### The square: an arc across the diagonal -/

section Diagonal

open Surface.IdealRealization
open GluingSanity (squareSide square)

/-- The lower piece of the arc across the diagonal of the square: the arc of the thickened ideal
triangle around the corner between the sides `1` and `0`, from the middle of the side `1`, at
the height `0` with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state
`μ`. -/
noncomputable def lowerPiece (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 0) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The upper piece of the arc across the diagonal of the square: the arc of the thickened ideal
triangle around the corner between the sides `1` and `0`, from the middle of the side `1`, at
the height `1` with state `ε`, to the middle of the side `0`, at the height `1 / 2` with state
`μ`. -/
noncomputable def upperPiece (ε μ : ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) :=
  arcTangle ((isFaceArc_cornerPath (k := 0) (isBoundarySide_triangleSide _)
    (isBoundarySide_triangleSide _)).isTangleParam (h₀ := 1) (h₁ := (0 + 1) / 2) (r := 1 / 5)
    (by norm_num) (by norm_num)) ε μ

/-- The lower piece is a vertical arc of the triangle from a point of the side `1`, at the
height `0`, to a point of the side `0`, at the height `1 / 2`. -/
theorem lowerPiece_isVerticalArc (ε μ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, p₁.2 = 0 ∧ p₂.2 = 1 / 2 ∧
      (lowerPiece ε μ).IsVerticalArc p₁ p₂ ε μ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := by
  have h : (lowerPiece ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, by norm_num, by norm_num, h,
    (triangle.isSidePoint_faceMap_sideAt () (0 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 0 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- The upper piece is a vertical arc of the triangle from a point of the side `1`, at the
height `1`, to a point of the side `0`, at the height `1 / 2`. -/
theorem upperPiece_isVerticalArc (ε μ : ℤˣ) :
    ∃ p₁ p₂ : IdealRealization triangleSide × ℝ, p₁.2 = 1 ∧ p₂.2 = 1 / 2 ∧
      (upperPiece ε μ).IsVerticalArc p₁ p₂ ε μ ∧
      p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) ∧
      p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := by
  have h : (upperPiece ε μ).IsVerticalArc _ _ ε μ :=
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  rw [faceCurve_cornerPath_zero, faceCurve_cornerPath_one] at h
  exact ⟨_, _, by norm_num, by norm_num, h,
    (triangle.isSidePoint_faceMap_sideAt () (0 + 1) (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet,
    (triangle.isSidePoint_faceMap_sideAt () 0 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩

/-- The lower pieces with the two states at the diagonal are different stated tangles. -/
theorem lowerPiece_ne (ε : ℤˣ) : lowerPiece ε 1 ≠ lowerPiece ε (-1) := fun e => by
  have h : ∀ μ : ℤˣ, (lowerPiece ε μ).IsVerticalArc _ _ ε μ := fun μ =>
    isVerticalArc_arcTangle_verticalBand (by norm_num) _
      ((isFaceArc_cornerPath (isBoundarySide_triangleSide _)
        (isBoundarySide_triangleSide _)).injOn_faceCurve Fact.out) ε μ
  exact absurd (VerticalArcSanity.label_eq (h 1) (e ▸ h (-1))).2 (by decide)

/-- **The lifts of the arc across the diagonal.**  When the square is cut into its two faces,
the arc across the diagonal has exactly two lifts, one for each state `μ` at the point where it
crosses the diagonal: its lower piece, with the states `ε₁` and `μ`, for the face `0`, and its
upper piece, with the states `ε₂` and `μ`, for the face `1`. -/
theorem isFaceLift_squareArc_iff (ε₁ ε₂ : ℤˣ)
    (K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) :
    StatedTangle.IsFaceLift squareFace (squareArc ε₁ ε₂) K₀ ↔
      ∃ μ : ℤˣ, K₀ = ![lowerPiece ε₁ μ, upperPiece ε₂ μ] := by
  have key : StatedTangle.IsGluing squareCut.map₁ squareCut.map₂ (squareArc ε₁ ε₂)
      (K₀ 0) (K₀ 1) ↔ ∃ μ : ℤˣ, K₀ 0 = lowerPiece ε₁ μ ∧ K₀ 1 = upperPiece ε₂ μ :=
    isGluing_crossArc_iff (side₁ := triangleSide) (side₂ := triangleSide) (side := squareSide)
      (φ₁ := fun _ => 0) (φ₂ := fun _ => 1) (ψ₁ := ![0, 1, 2]) (ψ₂ := ![0, 3, 4]) (f₁ := ())
      (f₂ := ()) (k := 0) (l := 0) (by decide) (by decide) (by decide) (by decide)
      squareCut.boundaryGluing (by decide) isCrossing_square (isBoundarySide_triangleSide 0)
      (isBoundarySide_triangleSide 0) (by norm_num) _ _ _ ε₁ ε₂ (K₀ 0) (K₀ 1)
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨μ, e0, e1⟩ := key.1 ⟨squareCut.boundaryGluing, h1 0, h1 1, h2 0, h2 1,
      fun l p₁ p₂ hp hh => h3 0 1 l p₁ p₂ hp hh⟩
    refine ⟨μ, funext fun f => ?_⟩
    fin_cases f
    · exact e0
    · exact e1
  · rintro ⟨μ, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key.2 ⟨μ, rfl, rfl⟩
    have hj₁ : Function.Injective squareCut.map₁ := h0.1.injective
    have hj₂ : Function.Injective squareCut.map₂ := h0.2.1.injective
    refine ⟨fun f => ?_, fun f => ?_, fun f g l p q hpq hh => ?_⟩
    · fin_cases f
      · exact h1
      · exact h2
    · fin_cases f
      · exact h3
      · exact h4
    · fin_cases f <;> fin_cases g
      · rw [show p = q from Prod.ext (hj₁ hpq) hh]
      · exact h5 l p q hpq hh
      · exact (h5 l q p hpq.symm hh.symm).symm
      · rw [show p = q from Prod.ext (hj₂ hpq) hh]

/-- **The arc across the diagonal is vertically transverse to the diagonal**, the only interior
edge of the square: it crosses the diagonal once, transversally, and its band is vertical. -/
theorem squareArc_isJointlyVerticallyTransverse (ε₁ ε₂ : ℤˣ) :
    (squareArc ε₁ ε₂).IsJointlyVerticallyTransverse
      fun e : {e : Fin 5 // ¬ square.IsBoundaryEdge e} => square.edgeSet e :=
  StatedTangle.IsVerticallyTransverse.isJointlyVerticallyTransverse
    (isVerticallyTransverse_arcTangle_crossCurve (side := squareSide) (by decide)
      isCrossing_square (by norm_num) (by norm_num) ε₁ ε₂)
    square_edgeSet_eq_of_not_isBoundaryEdge

variable {R : Type*} [CommRing R] {w : Rˣ}
  {TrS : (StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
    ↥(ChekhovFock.balanced w square.side)}

/-- **The state sum of the arc across the diagonal.**  A quantum trace of the square sends the
arc across the diagonal, with states `ε₁` and `ε₂`, after the embedding in the tensor product of
the balanced Chekhov–Fock algebras of the two faces, to the sum over the two states `μ` at the
diagonal of the tensor products of the values of the quantum trace of the triangle on its two
pieces: `∑ μ, tr (ε₁, μ) ⊗ tr (ε₂, μ)`. -/
theorem faceHom_trS_squareArc
    (hTrS : IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS)
    (ε₁ ε₂ : ℤˣ) :
    IsStatedQuantumTrace.faceHom w square triangle
        (TrS (op (StatedSkein.mk _ R w⁻¹ (squareArc ε₁ ε₂)))) =
      ∑ μ : ℤˣ, PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 0 ε₁ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₁ μ⟩ :
            ChekhovFock.balanced (R := R) w triangle.side),
        ⟨cornerValue w triangle.side () 0 ε₂ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₂ μ⟩] := by
  classical
  obtain ⟨ρ, trT, hρ, hval, hcomm⟩ := hTrS
  have hlift := (SplittingSanity.isTriangularDecomposition_iff_of_isFaceMapFamily
    isFaceMapFamily_squareFace hρ.1 hρ.2.1 ρ).1 hρ (squareArc ε₁ ε₂)
    (squareArc_isJointlyVerticallyTransverse ε₁ ε₂)
  have hne : (![lowerPiece ε₁ 1, upperPiece ε₂ 1] :
      Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) ≠
        ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)] :=
    fun e => lowerPiece_ne ε₁ (congrFun e 0)
  have hsum := finsum_eq_sum_of_support_subset
    (fun K₀ : Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide) =>
      ∑ᶠ _ : StatedTangle.IsFaceLift squareFace (squareArc ε₁ ε₂) K₀,
        PiTensorProduct.tprod R fun f => StatedSkein.mk IdealRealization.orientation R w⁻¹ (K₀ f))
    (s := {![lowerPiece ε₁ 1, upperPiece ε₂ 1], ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)]})
    (fun K₀ hK => by
      by_contra hmem
      refine hK ((finsum_eq_dif _).trans (dif_neg fun h => hmem ?_))
      obtain ⟨μ, rfl⟩ := (isFaceLift_squareArc_iff ε₁ ε₂ K₀).1 h
      rcases Int.units_eq_one_or μ with rfl | rfl <;> simp)
  rw [Finset.sum_pair hne, finsum_eq_dif,
    dif_pos ((isFaceLift_squareArc_iff ε₁ ε₂ _).2 ⟨1, rfl⟩), finsum_eq_dif,
    dif_pos ((isFaceLift_squareArc_iff ε₁ ε₂ _).2 ⟨-1, rfl⟩)] at hsum
  replace hlift := hlift.trans hsum
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [hcomm, hlift, map_add, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, hu,
    Finset.sum_pair (by decide)]
  have hterm : ∀ μ : ℤˣ,
      (fun f : Fin 2 => (trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
        (StatedSkein.mk IdealRealization.orientation R w⁻¹
          ((![lowerPiece ε₁ μ, upperPiece ε₂ μ] :
            Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) f))) =
        ![(⟨cornerValue w triangle.side () 0 ε₁ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₁ μ⟩ :
            ChekhovFock.balanced (R := R) w triangle.side),
        ⟨cornerValue w triangle.side () 0 ε₂ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₂ μ⟩] := by
    intro μ
    obtain ⟨p₁, p₂, -, -, hK, h₁, h₂⟩ := lowerPiece_isVerticalArc ε₁ μ
    obtain ⟨q₁, q₂, -, -, hL, k₁, k₂⟩ := upperPiece_isVerticalArc ε₂ μ
    funext f
    fin_cases f
    · exact Subtype.ext (hval (lowerPiece ε₁ μ) p₁ p₂ ε₁ μ 0 hK h₁ h₂)
    · exact Subtype.ext (hval (upperPiece ε₂ μ) q₁ q₂ ε₂ μ 0 hL k₁ k₂)
  rw [hterm 1, hterm (-1)]

/-- A term of the state sum of the arc across the diagonal whose two factors are not `0` is the
image of a Weyl ordered monomial of the square: `[Z₁ ^ ε₁ Z₀ ^ μ] ⊗ [Z₁ ^ ε₂ Z₀ ^ μ]`, the first
factor in the generators of the face `0` and the second in those of the face `1`, is the image
of `[Z₀ ^ μ Z₁ ^ ε₁ Z₃ ^ ε₂]`. -/
theorem tprod_cornerValue_eq_faceHom (w : Rˣ) (μ ε₁ ε₂ : ℤˣ) (h₁ : ¬ (ε₁ = -1 ∧ μ = 1))
    (h₂ : ¬ (ε₂ = -1 ∧ μ = 1))
    (hk : (![(μ : ℤ), ε₁, 0, ε₂, 0] : Fin 5 → ℤ) ∈ balancedExponents square.side) :
    PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 0 ε₁ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₁ μ⟩ :
            ChekhovFock.balanced (R := R) w triangle.side),
        ⟨cornerValue w triangle.side () 0 ε₂ μ,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₂ μ⟩] =
      IsStatedQuantumTrace.faceHom w square triangle
        ⟨ChekhovFock.monomial w square.side ![(μ : ℤ), ε₁, 0, ε₂, 0],
          ChekhovFock.monomial_mem_balanced w _ hk⟩ := by
  rw [faceHom_monomial hk]
  refine congrArg _ (funext (Fin.forall_fin_two.2 ⟨Subtype.ext ?_, Subtype.ext ?_⟩))
  · change cornerValue w triangle.side () 0 ε₁ μ = ChekhovFock.monomial w triangle.side _
    rw [(faceWeight_square ⟨_, hk⟩).1, cornerValue, if_neg h₁]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [triangle, triangleSide]
  · change cornerValue w triangle.side () 0 ε₂ μ = ChekhovFock.monomial w triangle.side _
    rw [(faceWeight_square ⟨_, hk⟩).2, cornerValue, if_neg h₂]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [triangle, triangleSide]

/-- **The value of a quantum trace on the arc across the diagonal of the square.**  Let `Z₀` be
the generator of the diagonal and `Z₁`, `Z₃` those of the sides through which the arc enters and
leaves.  Every quantum trace of the square sends the arc with states `ε₁`, `ε₂` to the Weyl
ordered monomial `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states are `+`: the state
`-` at the diagonal goes with all states at the ends, the state `+` only with the states `+` at
both ends. -/
theorem trS_squareArc
    (hTrS : IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS)
    (ε₁ ε₂ : ℤˣ) :
    (TrS (op (StatedSkein.mk _ R w⁻¹ (squareArc ε₁ ε₂))) : ChekhovFock R w square.side) =
      ChekhovFock.monomial w square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
        if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w square.side ![1, 1, 0, 1, 0]
        else 0 := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have hk : ∀ μ : ℤˣ,
      (![(μ : ℤ), ε₁, 0, ε₂, 0] : Fin 5 → ℤ) ∈ balancedExponents square.side := by
    intro μ
    rcases Int.units_eq_one_or μ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> exact fun f => by fin_cases f <;> decide
  have key := faceHom_trS_squareArc hTrS ε₁ ε₂
  rw [hu, Finset.sum_pair (by decide),
    tprod_cornerValue_eq_faceHom w (-1) ε₁ ε₂ (by simp) (by simp) (hk (-1))] at key
  by_cases h : ε₁ = 1 ∧ ε₂ = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [tprod_cornerValue_eq_faceHom w 1 1 1 (by decide) (by decide) (hk 1), ← map_add] at key
    rw [congrArg Subtype.val (faceHom_injective key), if_pos ⟨rfl, rfl⟩, add_comm]
    rfl
  · have hz : cornerValue (R := R) w triangle.side () 0 (-1) 1 = 0 :=
      cornerValue_neg_pos w _ () 0
    have h0 : PiTensorProduct.tprod R ![(⟨cornerValue w triangle.side () 0 ε₁ 1,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₁ 1⟩ :
            ChekhovFock.balanced (R := R) w triangle.side),
        ⟨cornerValue w triangle.side () 0 ε₂ 1,
          QuantumTraceSanity.cornerValue_mem_balanced w _ () injective_triangle_side 0 ε₂ 1⟩] = 0 := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl
      · rcases Int.units_eq_one_or ε₂ with rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ h
        · exact (PiTensorProduct.tprod R).map_coord_zero 1 (Subtype.ext hz)
      · exact (PiTensorProduct.tprod R).map_coord_zero 0 (Subtype.ext hz)
    rw [h0, zero_add] at key
    rw [congrArg Subtype.val (faceHom_injective key), if_neg h, add_zero]
    rfl

/-- **A real arc across the diagonal with its value.**  In the thickened square, for all states
`ε₁`, `ε₂` there is a vertical arc from a point of the edge `1`, with state `ε₁`, to a point of
the edge `3`, with state `ε₂`, two sides of the square in different faces, that every quantum
trace of the square sends to `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states are
`+`. -/
theorem exists_crossArc_forall_trS (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide))
      (p₁ p₂ : IdealRealization squareSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ p₁.1 ∈ square.edgeSet 1 ∧ p₂.1 ∈ square.edgeSet 3 ∧
        ∀ TrS : (StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
            ↥(ChekhovFock.balanced w square.side),
          IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS →
            (TrS (op (StatedSkein.mk _ R w⁻¹ K)) : ChekhovFock R w square.side) =
              ChekhovFock.monomial w square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
                if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w square.side ![1, 1, 0, 1, 0]
                else 0 :=
  ⟨squareArc ε₁ ε₂, _, _, squareArc_isVerticalArc ε₁ ε₂,
    (square.isSidePoint_faceMap_sideAt 0 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    (square.isSidePoint_faceMap_sideAt 1 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    fun _ hTrS => trS_squareArc hTrS ε₁ ε₂⟩

end Diagonal

/-! ### A homomorphism that is not a quantum trace -/

section Conjugation

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {E : Type*}

open Classical in
/-- In a single triangle, a weight on the edges that is even on the edge of one side and zero on
the other edges is balanced. -/
theorem single_two_mul_mem_balancedExponents (side : Unit → Fin 3 → E) (k : Fin 3) (n : ℤ) :
    (Pi.single (side () k) (2 * n) : E → ℤ) ∈ balancedExponents side := by
  have he : ∀ j : E, Even ((Pi.single (side () k) (2 * n) : E → ℤ) j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [even_two_mul n, Even.zero]
  exact fun f => ((he _).add (he _)).add (he _)

open Classical in
/-- The square of the generator of the side `k` of a single triangle, as a unit of the balanced
Chekhov–Fock algebra: the monomial with exponent `2` at the edge of this side, with inverse the
monomial with exponent `-2`. -/
noncomputable def sideSquare (w : Rˣ) (side : Unit → Fin 3 → E) (k : Fin 3) :
    (↥(ChekhovFock.balanced (R := R) w side))ˣ where
  val := ⟨ChekhovFock.monomial w side (Pi.single (side () k) (2 * 1)),
    ChekhovFock.monomial_mem_balanced w side (single_two_mul_mem_balancedExponents side k 1)⟩
  inv := ⟨ChekhovFock.monomial w side (-Pi.single (side () k) (2 * 1)),
    ChekhovFock.monomial_mem_balanced w side
      (neg_mem (single_two_mul_mem_balancedExponents side k 1))⟩
  val_inv := Subtype.ext <| by
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, ChekhovFock.monomial_mul_monomial, map_neg,
      Surface.edgeForm_self, neg_zero, zpow_zero, Units.val_one, one_smul, add_neg_cancel,
      ChekhovFock.monomial_zero]
  inv_val := Subtype.ext <| by
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, ChekhovFock.monomial_mul_monomial, map_neg,
      AddMonoidHom.neg_apply, Surface.edgeForm_self, neg_zero, zpow_zero, Units.val_one,
      one_smul, neg_add_cancel, ChekhovFock.monomial_zero]

open Classical in
/-- In a single triangle with three different edges, conjugation by the square of the generator
of the side `k` multiplies by `w⁻⁴` the value of the arc around the corner between the sides
`k + 1` and `k` with states `+`, `+`. -/
theorem sideSquare_mul_cornerValue_mul_inv (w : Rˣ) (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (k : Fin 3) :
    ((sideSquare w side k : ↥(ChekhovFock.balanced (R := R) w side)) : ChekhovFock R w side) *
        cornerValue w side () k 1 1 *
        (((sideSquare w side k)⁻¹ : (↥(ChekhovFock.balanced (R := R) w side))ˣ) :
          ChekhovFock R w side) =
      ((w ^ (-4 : ℤ) : Rˣ) : R) • cornerValue w side () k 1 1 := by
  have hu : ChekhovFock.monomial (R := R) w side (Pi.single (side () k) (2 * 1)) *
      ChekhovFock.monomial w side (-Pi.single (side () k) (2 * 1)) = 1 :=
    congrArg Subtype.val (sideSquare (R := R) w side k).val_inv
  have hσ : Surface.edgeForm side (Pi.single (side () k) (2 * 1))
      (Pi.single (side () (k + 1)) 1 + Pi.single (side () k) 1) = -2 := by
    rw [map_add, Surface.edgeForm_antisymm, edgeForm_corner side () hside k 1 (2 * 1),
      ChekhovFock.edgeForm_single_single, Surface.edgeForm_self]
    norm_num
  rw [cornerValue, if_neg (by decide), Units.val_one]
  change ChekhovFock.monomial w side (Pi.single (side () k) (2 * 1)) *
    ChekhovFock.monomial w side _ *
    ChekhovFock.monomial w side (-Pi.single (side () k) (2 * 1)) = _
  rw [ChekhovFock.monomial_mul_comm, hσ, smul_mul_assoc, mul_assoc, hu, mul_one]
  norm_num

variable {w : Rˣ}
  {TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
    ↥(ChekhovFock.balanced w triangle.side)}

/-- **Something that is not a quantum trace.**  Let `w ^ 4 ≠ 1`.  A quantum trace of the ideal
triangle followed by the conjugation by the square of the generator of a side, which is an
automorphism of the balanced Chekhov–Fock algebra, is a homomorphism of algebras that is not a
quantum trace: it sends the arc around the corner between the sides `k + 1` and `k` with states
`+`, `+` to `w⁻⁴` times the monomial that the quantum trace of the triangle gives it. -/
theorem not_isStatedQuantumTrace_conj_comp (hw : (w : R) ^ 4 ≠ 1) (k : Fin 3)
    (hTrS : IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS) :
    ¬ IsStatedQuantumTrace w IdealRealization.orientation triangle triangle
      ((MulSemiringAction.toAlgEquiv R ↥(ChekhovFock.balanced w triangle.side)
        (ConjAct.toConjAct (sideSquare w triangle.side k))).toAlgHom.comp TrS) := by
  intro hTrS'
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w k 1 1
  have h1 := trS_corner hTrS hK s₁.mem_edgeSet s₂.mem_edgeSet
  have h2 := trS_corner hTrS' hK s₁.mem_edgeSet s₂.mem_edgeSet
  rw [AlgHom.comp_apply] at h2
  erw [MulSemiringAction.toAlgEquiv_apply] at h2
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Subalgebra.coe_mul,
    Subalgebra.coe_mul, h1,
    sideSquare_mul_cornerValue_mul_inv w triangle.side injective_triangle_side k] at h2
  obtain ⟨b, hb⟩ : ∃ b, cornerValue (R := R) w triangle.side () k 1 1 =
      ChekhovFock.monomial w triangle.side b := ⟨_, by rw [cornerValue, if_neg (by decide)]⟩
  rw [hb] at h2
  have h4 := congrArg (fun x => QuantumTorus.coeff _ _ x b) h2
  simp only [ChekhovFock.monomial_eq_e, map_smul, QuantumTorus.coeff_e, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h4
  have h5 : (w ^ (-4 : ℤ) : Rˣ) = 1 := Units.ext h4
  have h6 : w ^ 4 = 1 := by
    have h7 : w ^ (-4 : ℤ) * w ^ (4 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add]
      norm_num
    rw [h5, one_mul] at h7
    exact h7
  exact hw (by rw [← Units.val_pow_eq_pow_val, h6, Units.val_one])

end Conjugation

/-! ### The quantum trace exists and is unique -/

section Existence

open Surface.IdealRealization
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R]

/-- **The quantum trace exists and is unique.**  Let `lam` be a smooth ideal triangulation of an
oriented surface `S`, with positively oriented faces, read on a smooth ideal triangle `(D, τ)`.
Over every commutative ring and for every unit `w`, the stated skein algebra of `S` has exactly
one quantum trace: the triangular decomposition exists by cutting `S` along the edges of `lam`,
the corner values define a homomorphism on the stated skein algebra of the triangle, and the
tensor power of this homomorphism sends the image of the triangular decomposition into the image
of the balanced Chekhov–Fock algebra of `lam`. -/
theorem existsUnique_isStatedQuantumTrace_of_isSmooth (w : Rˣ) {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
    [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side),
      IsStatedQuantumTrace w o' lam τ TrS :=
  existsUnique_isStatedQuantumTrace w hτ h

/-- **The quantum trace of the ideal triangle.**  The ideal triangle with its charts, read on
itself, has exactly one quantum trace, and this homomorphism sends the class of every vertical
arc from a point of the side `k + 1`, with state `ε₁`, to a point of the side `k`, with state
`ε₂`, to `cornerValue w _ () k ε₁ ε₂`: to `0` for the states `(-, +)`, and to the Weyl ordered
monomial `[Z_{k+1} ^ ε₁ Z_k ^ ε₂]` otherwise. -/
theorem existsUnique_isStatedQuantumTrace_triangle (w : Rˣ) :
    ∃! TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
        ↥(ChekhovFock.balanced w triangle.side),
      IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS ∧
        ∀ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
          (p₁ p₂ : IdealRealization triangleSide × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
          K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ triangle.edgeSet (triangle.side () (k + 1)) →
          p₂.1 ∈ triangle.edgeSet (triangle.side () k) →
            (TrS (op (StatedSkein.mk _ R w⁻¹ K)) : ChekhovFock R w triangle.side) =
              cornerValue w triangle.side () k ε₁ ε₂ := by
  obtain ⟨TrS, hTrS, huniq⟩ :=
    existsUnique_isStatedQuantumTrace (R := R) w triangle_isSmooth triangle_isSmooth
  exact ⟨TrS, ⟨hTrS, fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ => trS_corner hTrS hK h₁ h₂⟩,
    fun T hT => huniq T hT.1⟩

/-- **The quantum trace of the square.**  The square cut by a diagonal into two triangles has
exactly one quantum trace, and this homomorphism sends the arc across the diagonal with the
states `ε₁`, `ε₂` to the state sum `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states
are `+`, and the arc around a corner of the square with the states `ε₁`, `ε₂` to
`[Z₂ ^ ε₁ Z₁ ^ ε₂]`, or to `0` for the states `(-, +)`. -/
theorem existsUnique_isStatedQuantumTrace_square (w : Rˣ) :
    ∃! TrS : (StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
        ↥(ChekhovFock.balanced w square.side),
      IsStatedQuantumTrace w IdealRealization.orientation square triangle TrS ∧
        (∀ ε₁ ε₂ : ℤˣ,
          (TrS (op (StatedSkein.mk _ R w⁻¹ (squareArc ε₁ ε₂))) : ChekhovFock R w square.side) =
            ChekhovFock.monomial w square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
              if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w square.side ![1, 1, 0, 1, 0]
              else 0) ∧
        ∀ ε₁ ε₂ : ℤˣ,
          (TrS (op (StatedSkein.mk _ R w⁻¹ (squareCornerArc ε₁ ε₂))) :
              ChekhovFock R w square.side) =
            if ε₁ = -1 ∧ ε₂ = 1 then 0
            else ChekhovFock.monomial w square.side ![0, (ε₂ : ℤ), (ε₁ : ℤ), 0, 0] := by
  obtain ⟨TrS, hTrS, huniq⟩ :=
    existsUnique_isStatedQuantumTrace (R := R) w triangle_isSmooth square_isSmooth
  exact ⟨TrS, ⟨hTrS, trS_squareArc hTrS, trS_squareCornerArc hTrS⟩, fun T hT => huniq T hT.1⟩

/-- **The quantum torus of the survey.**  Korinman's balanced Chekhov–Fock algebra `Z_ω(Σ, Δ)`,
the quantum torus of the balanced maps with the Weil–Petersson form
`(a, b) ↦ ∑ a(e) b(e') (a_{e,e'} - a_{e',e})`, which is the negative of `Surface.edgeForm`, is
the opposite of the balanced Chekhov–Fock algebra, each monomial going to itself. -/
theorem exists_surveyTorus_equiv_op {F E : Type*} [Fintype F] (w : Rˣ) (side : F → Fin 3 → E) :
    ∃ ψ : QuantumTorus R w (-(((Surface.edgeForm side).compl₂
          (Surface.balancedExponents side).subtype).comp
            (Surface.balancedExponents side).subtype)) ≃ₐ[R]
        (↥(ChekhovFock.balanced (R := R) w side))ᵐᵒᵖ,
      ∀ k, ((unop (ψ (QuantumTorus.e w _ k)) : ↥(ChekhovFock.balanced (R := R) w side)) :
          ChekhovFock R w side) =
        ChekhovFock.monomial w side (k : E → ℤ) := by
  set B := ((Surface.edgeForm side).compl₂ (Surface.balancedExponents side).subtype).comp
    (Surface.balancedExponents side).subtype with hB
  have hanti : ∀ a b, B b a = -B a b := fun a b => Surface.edgeForm_antisymm side _ _
  let g : QuantumTorus R w B ≃ₐ[R] ↥(ChekhovFock.balanced (R := R) w side) :=
    ChekhovFock.balancedEquiv w side
  let f : QuantumTorus R w (-B) →ₐ[R] (↥(ChekhovFock.balanced (R := R) w side))ᵐᵒᵖ :=
    QuantumTorus.lift (fun k => op (g (QuantumTorus.e w B k)))
      (fun a b => by
        rw [← op_mul, ← map_mul, QuantumTorus.e_mul_e, map_smul, op_smul, hanti, add_comm b a]
        rfl)
      (by rw [QuantumTorus.e_zero, map_one, op_one])
  let h : QuantumTorus R w B →ₐ[R] (QuantumTorus R w (-B))ᵐᵒᵖ :=
    QuantumTorus.lift (fun k => op (QuantumTorus.e w (-B) k))
      (fun a b => by
        rw [← op_mul, QuantumTorus.e_mul_e, op_smul, AddMonoidHom.neg_apply,
          AddMonoidHom.neg_apply, hanti, neg_neg, add_comm b a])
      (by rw [QuantumTorus.e_zero, op_one])
  have hf : ∀ k, f (QuantumTorus.e w (-B) k) = op (g (QuantumTorus.e w B k)) := fun k =>
    QuantumTorus.lift_e _ _ _ k
  have hh : ∀ k, h (QuantumTorus.e w B k) = op (QuantumTorus.e w (-B) k) := fun k =>
    QuantumTorus.lift_e _ _ _ k
  have hleft : ∀ x, unop (h (g.symm (unop (f x)))) = x := fun x => by
    have e : (unop ∘ h ∘ g.symm ∘ unop ∘ f) x =
        LinearMap.id (R := R) (M := QuantumTorus R w (-B)) x := by
      refine LinearMap.congr_fun (f := ((opLinearEquiv R).symm.toLinearMap ∘ₗ h.toLinearMap ∘ₗ
        g.symm.toLinearMap ∘ₗ (opLinearEquiv R).symm.toLinearMap ∘ₗ f.toLinearMap))
        (QuantumTorus.linearMap_ext fun k => ?_) x
      simp [hf, hh]
    exact e
  have hright : ∀ y, f (unop (h (g.symm (unop y)))) = y := fun y => by
    obtain ⟨z, rfl⟩ : ∃ z, op (g z) = y := ⟨g.symm (unop y), by simp⟩
    rw [unop_op, g.symm_apply_apply]
    refine LinearMap.congr_fun (f := (f.toLinearMap ∘ₗ (opLinearEquiv R).symm.toLinearMap ∘ₗ
      h.toLinearMap)) (g := (opLinearEquiv R).toLinearMap ∘ₗ g.toLinearMap)
      (QuantumTorus.linearMap_ext fun k => ?_) z
    simp [hf, hh]
  refine ⟨AlgEquiv.ofBijective f
    ⟨Function.LeftInverse.injective (g := fun y => unop (h (g.symm (unop y)))) hleft,
      Function.RightInverse.surjective (g := fun y => unop (h (g.symm (unop y)))) hright⟩,
    fun k => ?_⟩
  change ((unop (f (QuantumTorus.e w (-B) k)) : ↥(ChekhovFock.balanced (R := R) w side)) :
    ChekhovFock R w side) = _
  rw [hf, unop_op]
  exact ChekhovFock.coe_balancedEquiv_e w side k

/-- **Definition 3.10 of the survey, word for word, on the triangle.**  There is a morphism of
algebras, preserving the order of products, from the stated skein algebra `S_A(T)` to the
survey's torus `Z_ω(T)` that sends the arcs around a corner to `0` for the states `(-, +)` and
to the monomial `Z ^ k` with `k` equal to `ε₁`, `ε₂` on the two sides and `0` on the third
otherwise: it is the quantum trace of the triangle read through the isomorphism with the
opposite algebra. -/
theorem exists_surveyTrace_triangle (w : Rˣ) :
    ∃ Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
        QuantumTorus R w (-(((Surface.edgeForm triangle.side).compl₂
          (Surface.balancedExponents triangle.side).subtype).comp
            (Surface.balancedExponents triangle.side).subtype)),
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
        (p₁ p₂ : IdealRealization triangleSide × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
        K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ triangle.edgeSet (triangle.side () (k + 1)) →
        p₂.1 ∈ triangle.edgeSet (triangle.side () k) →
        (ε₁ = -1 ∧ ε₂ = 1 → Tr (StatedSkein.mk _ R w⁻¹ K) = 0) ∧
        (¬ (ε₁ = -1 ∧ ε₂ = 1) → ∀ a : Surface.balancedExponents triangle.side,
          (a : Fin 3 → ℤ) = Pi.single (triangle.side () (k + 1)) (ε₁ : ℤ) +
            Pi.single (triangle.side () k) (ε₂ : ℤ) →
          Tr (StatedSkein.mk _ R w⁻¹ K) = QuantumTorus.e w _ a) := by
  obtain ⟨ψ, hψ⟩ := exists_surveyTorus_equiv_op (R := R) w triangle.side
  obtain ⟨TrS, ⟨-, hTrS⟩, -⟩ := existsUnique_isStatedQuantumTrace_triangle (R := R) w
  refine ⟨ψ.symm.toAlgHom.comp (AlgHom.opComm.symm TrS),
    fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ => ⟨fun hbad => ?_, fun hgood a ha => ?_⟩⟩
  · apply ψ.injective
    rw [map_zero]
    refine unop_injective (Subtype.ext ?_)
    simpa [cornerValue, hbad] using hTrS K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
  · apply ψ.injective
    refine unop_injective (Subtype.ext ?_)
    rw [hψ, ha]
    have hv := hTrS K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
    rw [cornerValue, if_neg hgood] at hv
    convert hv using 1
    · simp
    · congr!

end Existence

/-! ### Definition 3.10 of the survey, in the order of its products -/

section Survey

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F]

/-- The form of the survey's balanced Chekhov–Fock algebra: minus the edge form, on balanced
weights (`surveyForm_eq_sum`). -/
def surveyForm (side : F → Fin 3 → E) :
    balancedExponents side →+ balancedExponents side →+ ℤ :=
  -(((Surface.edgeForm side).compl₂ (balancedExponents side).subtype).comp
    (balancedExponents side).subtype)

open Classical in
/-- The number of faces in which one passes counterclockwise from the edge `e` to the edge `e'`,
the sides `0, 1, 2` of a face following each other counterclockwise. -/
noncomputable def passCount (side : F → Fin 3 → E) (e e' : E) : ℕ :=
  (Finset.univ.filter fun p : F × Fin 3 => side p.1 p.2 = e ∧ side p.1 (p.2 + 1) = e').card

/-- **The Weil–Petersson form, by the formula of Definition 3.3 of the survey.**  With `a e e'`
the number of counterclockwise passages from `e` to `e'`, the form of the survey's torus is
`∑ k₁(e) k₂(e') (a e e' - a e' e)`. -/
theorem surveyForm_eq_sum [Fintype E] (side : F → Fin 3 → E)
    (k₁ k₂ : balancedExponents side) :
    surveyForm side k₁ k₂ = ∑ e, ∑ e', (k₁ : E → ℤ) e * (k₂ : E → ℤ) e' *
      ((passCount side e e' : ℤ) - passCount side e' e) := by
  classical
  change -Surface.edgeForm side (k₁ : E → ℤ) (k₂ : E → ℤ) = _
  rw [Surface.edgeForm_apply]
  have key : ∀ a b : E → ℤ, ∑ e, ∑ e', a e * b e' * (passCount side e e' : ℤ) =
      ∑ f, ∑ k : Fin 3, a (side f k) * b (side f (k + 1)) := by
    intro a b
    simp only [passCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
    simp [ite_and]
  have key' : ∑ e, ∑ e', (k₁ : E → ℤ) e * (k₂ : E → ℤ) e' * (passCount side e' e : ℤ) =
      ∑ f, ∑ k : Fin 3, (k₂ : E → ℤ) (side f k) * (k₁ : E → ℤ) (side f (k + 1)) := by
    rw [← key, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsplit : (∑ e, ∑ e', (k₁ : E → ℤ) e * (k₂ : E → ℤ) e' *
        ((passCount side e e' : ℤ) - passCount side e' e)) =
      (∑ e, ∑ e', (k₁ : E → ℤ) e * (k₂ : E → ℤ) e' * (passCount side e e' : ℤ)) -
        ∑ e, ∑ e', (k₁ : E → ℤ) e * (k₂ : E → ℤ) e' * (passCount side e' e : ℤ) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hsplit, key, key', ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The isomorphism of the survey's torus with the opposite of the balanced Chekhov–Fock
algebra, each monomial going to itself. -/
noncomputable def surveyEquiv (w : Rˣ) (side : F → Fin 3 → E) :
    QuantumTorus R w (surveyForm side) ≃ₐ[R] (↥(ChekhovFock.balanced (R := R) w side))ᵐᵒᵖ :=
  (exists_surveyTorus_equiv_op w side).choose

theorem coe_unop_surveyEquiv_e (w : Rˣ) (side : F → Fin 3 → E) (k : balancedExponents side) :
    ((unop (surveyEquiv w side (QuantumTorus.e w _ k)) :
      ↥(ChekhovFock.balanced (R := R) w side)) : ChekhovFock R w side) =
      ChekhovFock.monomial w side (k : E → ℤ) :=
  (exists_surveyTorus_equiv_op w side).choose_spec k

/-- A homomorphism from the opposite of an algebra `A` to the balanced Chekhov–Fock algebra,
read as a homomorphism, in the order of the products of `A`, to the survey's torus. -/
noncomputable def surveyRead (w : Rˣ) (side : F → Fin 3 → E) {A : Type*} [Ring A] [Algebra R A]
    (f : Aᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced (R := R) w side)) :
    A →ₐ[R] QuantumTorus R w (surveyForm side) :=
  (surveyEquiv w side).symm.toAlgHom.comp (AlgHom.opComm.symm f)

theorem unop_surveyEquiv_surveyRead (w : Rˣ) (side : F → Fin 3 → E) {A : Type*} [Ring A]
    [Algebra R A] (f : Aᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced (R := R) w side)) (x : A) :
    unop (surveyEquiv w side (surveyRead w side f x)) = f (op x) := by
  change unop (surveyEquiv w side ((surveyEquiv w side).symm (AlgHom.opComm.symm f x))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem surveyRead_bijective (w : Rˣ) (side : F → Fin 3 → E) {A : Type*} [Ring A]
    [Algebra R A] : Function.Bijective (surveyRead (A := A) w side) := by
  refine ⟨fun f g h => AlgHom.ext fun a => ?_, fun g => ?_⟩
  · rw [← op_unop a, ← unop_surveyEquiv_surveyRead, h, unop_surveyEquiv_surveyRead]
  · refine ⟨AlgHom.opComm ((surveyEquiv w side).toAlgHom.comp g), AlgHom.ext fun x => ?_⟩
    refine (surveyEquiv w side).injective (unop_injective ?_)
    rw [unop_surveyEquiv_surveyRead]
    rfl

/-- In a triangle with three different edges, the sum of two states on two sides is balanced. -/
theorem single_add_single_mem_balancedExponents [DecidableEq E] (side : Unit → Fin 3 → E)
    (hside : Function.Injective (side ())) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    Pi.single (side () (k + 1)) (ε₁ : ℤ) + Pi.single (side () k) (ε₂ : ℤ) ∈
      balancedExponents side := by
  intro f
  simp only [Pi.add_apply, Pi.single_apply, hside.eq_iff]
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> fin_cases k <;> decide

open Classical in
/-- **Definition 3.10 of the survey.**  `Tr` is a morphism of algebras `S_A(S) → Z_ω(S, lam)`,
both with the survey's own products, and the diagram of the definition commutes: `θ` is the cut
of the torus into the faces, `ρ` that of the skein algebra, and `trT` a morphism of algebras
`S_A(T) → Z_ω(T)` with the values of the triangle on the corner arcs. -/
def SurveyDefinition (w : Rˣ) {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} (o' : Manifold.Orientation (𝓡∂ 2) D)
    (lam : IdealTriangulation S F E) (τ : IdealTriangulation D Unit (Fin 3))
    (Tr : StatedSkein o R w⁻¹ →ₐ[R] QuantumTorus R w (surveyForm lam.side)) : Prop :=
  ∃ (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (trT : StatedSkein o' R w⁻¹ →ₐ[R] QuantumTorus R w (surveyForm τ.side))
    (θ : QuantumTorus R w (surveyForm lam.side) →ₐ[R]
      ⨂[R] _ : F, QuantumTorus R w (surveyForm τ.side)),
    IsTriangularDecomposition lam τ ρ ∧
    (∀ k, θ (QuantumTorus.e w _ k) = PiTensorProduct.tprod R fun f =>
      QuantumTorus.e w _ (IsStatedQuantumTrace.faceWeight lam τ f k)) ∧
    (∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      (ε₁ = -1 ∧ ε₂ = 1 → trT (StatedSkein.mk _ R w⁻¹ K) = 0) ∧
      (¬ (ε₁ = -1 ∧ ε₂ = 1) → ∀ a : balancedExponents τ.side,
        (a : Fin 3 → ℤ) = Pi.single (τ.side () (k + 1)) (ε₁ : ℤ) +
          Pi.single (τ.side () k) (ε₂ : ℤ) →
        trT (StatedSkein.mk _ R w⁻¹ K) = QuantumTorus.e w _ a)) ∧
    ∀ x, θ (Tr x) = PiTensorProduct.map (fun _ => trT.toLinearMap) (ρ x)

variable (w : Rˣ) {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace is the one of the survey, which keeps the order of products.**  A
homomorphism `TrS` on the opposite algebras is a quantum trace exactly when, read in the
survey's torus, it is a morphism `S_A(S) → Z_ω(S, lam)` as in Definition 3.10. -/
theorem isStatedQuantumTrace_iff_surveyDefinition
    (TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)) :
    IsStatedQuantumTrace w o' lam τ TrS ↔
      SurveyDefinition w o' lam τ (surveyRead w lam.side TrS) := by
  classical
  let L : QuantumTorus R w (surveyForm τ.side) ≃ₗ[R] ↥(ChekhovFock.balanced (R := R) w τ.side) :=
    (surveyEquiv w τ.side).toLinearEquiv.trans (opLinearEquiv R).symm
  have hLe : ∀ a, (L (QuantumTorus.e w _ a) : ChekhovFock R w τ.side) =
      ChekhovFock.monomial w τ.side (a : Fin 3 → ℤ) := coe_unop_surveyEquiv_e w τ.side
  have hLmul : ∀ a b, L.toLinearMap (a * b) = L.toLinearMap b * L.toLinearMap a := fun a b => by
    change unop (surveyEquiv w τ.side (a * b)) = _
    rw [map_mul, unop_mul]
    rfl
  set M := PiTensorProduct.congr (fun _ : F => L) with hM
  have hMap : ∀ z, M z = PiTensorProduct.map (fun _ : F => L.toLinearMap) z := fun z => rfl
  have hMone : M 1 = 1 := by
    rw [hMap, PiTensorProduct.one_def, PiTensorProduct.map_tprod]
    have h1 : L.toLinearMap 1 = 1 := by
      change unop (surveyEquiv w τ.side 1) = 1
      rw [map_one, unop_one]
    simp only [Pi.one_apply, h1]
    rfl
  have hMmul : ∀ a b, M (a * b) = M b * M a := fun a b => by
    simp only [hMap]
    exact PiTensorProduct.map_mul_of_forall_map_mul_eq L.toLinearMap hLmul a b
  have hMe : ∀ k, M (PiTensorProduct.tprod R fun f =>
        QuantumTorus.e w _ (IsStatedQuantumTrace.faceWeight lam τ f k)) =
      IsStatedQuantumTrace.faceHom w lam τ
        (unop (surveyEquiv w lam.side (QuantumTorus.e w _ k))) := fun k => by
    have hk : unop (surveyEquiv (R := R) w lam.side (QuantumTorus.e w _ k)) =
        ⟨ChekhovFock.monomial w lam.side (k : E → ℤ),
          ChekhovFock.monomial_mem_balanced w lam.side k.2⟩ :=
      Subtype.ext (coe_unop_surveyEquiv_e w lam.side k)
    rw [hMap, PiTensorProduct.map_tprod, hk, IsStatedQuantumTrace.faceHom_monomial w lam τ k.2]
    exact congrArg _ (funext fun f => Subtype.ext (hLe _))
  constructor
  · rintro ⟨ρ, trT, hρ, hval, hsq⟩
    let Fθ : QuantumTorus R w (surveyForm lam.side) →ₗ[R]
        ⨂[R] _ : F, QuantumTorus R w (surveyForm τ.side) :=
      M.symm.toLinearMap ∘ₗ (IsStatedQuantumTrace.faceHom w lam τ).toLinearMap ∘ₗ
        (opLinearEquiv R).symm.toLinearMap ∘ₗ (surveyEquiv w lam.side).toLinearMap
    have hFθ : ∀ y, M (Fθ y) = IsStatedQuantumTrace.faceHom w lam τ
        (unop (surveyEquiv w lam.side y)) := fun y => M.apply_symm_apply _
    let θ := AlgHom.ofLinearMap Fθ
      (M.injective (by rw [hFθ, map_one, unop_one, map_one, hMone]))
      (fun a b => M.injective (by rw [hMmul, hFθ, hFθ, hFθ, map_mul, unop_mul, map_mul]))
    refine ⟨ρ, surveyRead w τ.side trT, θ, hρ,
      fun k => M.injective ((hFθ _).trans (hMe k).symm), ?_, fun x => M.injective ?_⟩
    · intro K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
      have hv := hval K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
      refine ⟨fun hbad => (surveyEquiv w τ.side).injective (unop_injective (Subtype.ext ?_)),
        fun hgood a ha => (surveyEquiv w τ.side).injective (unop_injective (Subtype.ext ?_))⟩
      · rw [unop_surveyEquiv_surveyRead, map_zero, unop_zero, ZeroMemClass.coe_zero]
        simpa [cornerValue, hbad] using hv
      · rw [unop_surveyEquiv_surveyRead, coe_unop_surveyEquiv_e]
        rw [cornerValue, if_neg hgood] at hv
        refine hv.trans ?_
        rw [ha]
        congr!
    · change M (Fθ _) = _
      rw [hFθ, unop_surveyEquiv_surveyRead, hsq, hMap, ← LinearMap.comp_apply,
        ← PiTensorProduct.map_comp]
      congr! 3
      refine LinearMap.ext fun y => ?_
      exact (unop_surveyEquiv_surveyRead w τ.side trT y).symm
  · rintro ⟨ρ, trT', θ, hρ, hθ, hval, hsq⟩
    obtain ⟨trT, rfl⟩ := (surveyRead_bijective w τ.side).2 trT'
    refine ⟨ρ, trT, hρ, fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ => ?_, fun x => ?_⟩
    · obtain ⟨hb, hg⟩ := hval K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
      change ((trT (op (StatedSkein.mk _ R w⁻¹ K)) : ↥(ChekhovFock.balanced w τ.side)) :
        ChekhovFock R w τ.side) = _
      rw [← unop_surveyEquiv_surveyRead]
      by_cases hbad : ε₁ = -1 ∧ ε₂ = 1
      · rw [hb hbad, cornerValue, if_pos hbad, map_zero, unop_zero, ZeroMemClass.coe_zero]
      · rw [hg hbad ⟨_, single_add_single_mem_balancedExponents τ.side (side_unit_injective τ)
          k ε₁ ε₂⟩ rfl, coe_unop_surveyEquiv_e, cornerValue, if_neg hbad]
        congr!
    · have hMθ : M.toLinearMap ∘ₗ θ.toLinearMap =
          (IsStatedQuantumTrace.faceHom w lam τ).toLinearMap ∘ₗ
            (opLinearEquiv R).symm.toLinearMap ∘ₗ (surveyEquiv w lam.side).toLinearMap :=
        QuantumTorus.linearMap_ext fun k => by
          change M (θ _) = _
          rw [hθ, hMe]
          rfl
      rw [← unop_surveyEquiv_surveyRead]
      refine (LinearMap.congr_fun hMθ (surveyRead w lam.side TrS x)).symm.trans ?_
      change M (θ _) = _
      rw [hsq, hMap, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      congr! 3
      refine LinearMap.ext fun y => ?_
      exact unop_surveyEquiv_surveyRead w τ.side trT y

/-- **Definition 3.10 has exactly one solution on every triangulated surface.**  There is one
and only one morphism of algebras `S_A(S) → Z_ω(S, lam)`, with the survey's products on both
sides, that makes the diagram of the definition commute. -/
theorem existsUnique_surveyDefinition (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! Tr : StatedSkein o R w⁻¹ →ₐ[R] QuantumTorus R w (surveyForm lam.side),
      SurveyDefinition w o' lam τ Tr := by
  obtain ⟨TrS, hTrS, huniq⟩ := existsUnique_isStatedQuantumTrace (R := R) w hτ h
  refine ⟨surveyRead w lam.side TrS, (isStatedQuantumTrace_iff_surveyDefinition w TrS).1 hTrS,
    fun Tr hTr => ?_⟩
  obtain ⟨T, rfl⟩ := (surveyRead_bijective w lam.side).2 Tr
  rw [huniq T ((isStatedQuantumTrace_iff_surveyDefinition w T).2 hTr)]

/-- **Without the opposite algebra there is, as we formalise it, no quantum trace.**  A morphism of algebras from the
stated skein algebra of the triangle to the balanced Chekhov–Fock algebra itself, with the
product kept, has, as we read the conventions, the values of the quantum trace on the arcs around the corners only if
`w⁴ = 1`: relation (41), as we formalise it, otherwise fails on two arcs with all states `+`. -/
theorem pow_four_eq_one_of_algHom_triangleValues (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (g : StatedSkein o' R w⁻¹ →ₐ[R] ↥(ChekhovFock.balanced w τ.side))
    (hg : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (g (StatedSkein.mk o' R w⁻¹ K) : ChekhovFock R w τ.side)) :
    (w : R) ^ 4 = 1 := by
  have hinj := side_unit_injective τ
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ () hinj R w⁻¹
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  obtain ⟨A, a₁, a₂, hA, hA₁, hA₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (2 + 1) 1 1
  obtain ⟨B, b₁, b₂, hB, hB₁, hB₂⟩ := exists_isVerticalArc_mem_edgeSet hτ 2 1 1
  have e := TriangleAlgebra.gen_mul_gen_exchange (R := R) (r := w⁻¹) 2 1 1 1 1
  rw [TriangleAlgebra.cup_self, mul_zero, zero_smul, sub_zero] at e
  have e' := congrArg g (congrArg ψ e)
  rw [map_mul ψ, map_smul ψ, map_mul ψ, map_mul g, map_smul g, map_mul g] at e'
  have h := congrArg Subtype.val e'
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, Subalgebra.coe_mul, hψ (2 + 1) 1 1 A a₁ a₂ hA hA₁ hA₂, hψ 2 1 1 B b₁ b₂ hB hB₁ hB₂] at h
  have hgA := hg A a₁ a₂ 1 1 (2 + 1) hA hA₁ hA₂
  have hgB := hg B b₁ b₂ 1 1 2 hB hB₁ hB₂
  dsimp only at hgA hgB
  have vA : (g (StatedSkein.mk o' R w⁻¹ A) : ChekhovFock R w τ.side) =
      cornerValue w τ.side () 0 1 1 := by
    rw [← h2]
    exact hgA
  have vB : (g (StatedSkein.mk o' R w⁻¹ B) : ChekhovFock R w τ.side) =
      cornerValue w τ.side () (0 + 2) 1 1 := by
    rw [zero_add]
    exact hgB
  rw [vA, vB, cornerValue_mul_cornerValue_pred_swap w τ.side hinj 0 (by decide) (by decide),
    cornerValue_mul_cornerValue_pred w τ.side hinj 0 (by decide) (by decide), smul_smul] at h
  have key : ∀ (v : Fin 3 → ℤ) (c d : R),
      c • ChekhovFock.monomial w τ.side v = d • ChekhovFock.monomial w τ.side v → c = d := by
    intro v c d e
    simpa [ChekhovFock.monomial_eq_e, QuantumTorus.coeff_e, Finsupp.single_apply] using
      congrArg (fun x => QuantumTorus.coeff w (Surface.edgeForm τ.side) x v) e
  rw [← Units.val_mul] at h
  norm_num at h
  have hu : (w : Rˣ) ^ (1 : ℤ) = w⁻¹ ^ 2 * w ^ (-1 : ℤ) := by
    simpa using Units.ext (key _ _ _ h)
  have h4 : w ^ 4 = 1 := by
    calc w ^ 4 = w ^ (1 : ℤ) * (w ^ 2 * w) := by rw [zpow_one, ← pow_succ, ← pow_succ']
      _ = 1 := by rw [hu, zpow_neg_one]; group
  rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]

end Survey

/-! ### The other forms of the quantum trace -/

section OtherForms

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v}
  {E : Type t} [Fintype F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **The quantum trace is the one of Theorem 11 of Bonahon and Wong.**  On the classes of the
coarse stated skein algebra every quantum trace agrees with the family of that theorem, which is
characterised by the state sums and the Elementary Cases. -/
theorem trS_ofTangleSkein_eq (hTrS : IsStatedQuantumTrace w o' lam τ TrS)
    (hTr : IsQuantumTrace w Tr) (h : lam.IsSmooth (𝓡∂ 2) o)
    (x : CoarseStatedSkein o R (w⁻¹ ^ 2)) :
    TrS (op (StatedSkein.ofTangleSkein o R w⁻¹ x)) = Tr S o F E lam h (op x) := by
  obtain ⟨ρ, trT, hρ, hval, hsq⟩ := hTrS
  exact IsStatedQuantumTrace.faceHom_injective w lam τ
    ((hsq _).trans (hTr.faceHom_apply_eq_map_triangularDecomposition h hρ hval x).symm)

/-- On a stated tangle the quantum trace has the value of Bonahon and Wong's trace. -/
theorem trS_mk_eq (hTrS : IsStatedQuantumTrace w o' lam τ TrS)
    (hTr : IsQuantumTrace w Tr) (h : lam.IsSmooth (𝓡∂ 2) o)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    TrS (op (StatedSkein.mk o R w⁻¹ K)) = Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) := by
  rw [← StatedSkein.ofTangleSkein_mk]
  exact trS_ofTangleSkein_eq hTrS hTr h _

/-- **After `faceHom` the quantum trace is Lê's cutting trace**: the tensor power of the trace of
the triangle after the cut of the skein algebra into the faces. -/
theorem cuttingTrace_eq_map_faceHom_trS (hTrS : IsStatedQuantumTrace w o' lam τ TrS)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o') (x : StatedSkein o R w⁻¹) :
    cuttingTrace w h hτ (op x) =
      PiTensorProduct.map (fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
        (IsStatedQuantumTrace.faceHom w lam τ (TrS (op x))) := by
  obtain ⟨ρ, trT, hρ, hval, hsq⟩ := hTrS
  rw [hsq x, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hc : cuttingTriangleMap w hτ = (ChekhovFock.balanced w τ.side).val.comp trT :=
    (Classical.choose_spec (existsUnique_algHom_op_cornerValue (R := R) w hτ)).2
      ((ChekhovFock.balanced w τ.side).val.comp trT)
      (fun k ε ε' K p₁ p₂ hK h₁ h₂ => hval K p₁ p₂ ε ε' k hK h₁ h₂) |>.symm
  rw [(existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ).unique hρ
    (Classical.choose_spec (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ)).1]
  change PiTensorProduct.map _ _ = _
  rw [hc]
  rfl

/-- **One notion in two readings.**  A homomorphism from the opposite skein algebra is a quantum
trace exactly when the same map, read as one to the opposite Chekhov–Fock algebra, is
`Skein.IsTriangulationQuantumTrace`. -/
theorem isStatedQuantumTrace_iff_isTriangulationQuantumTrace :
    IsStatedQuantumTrace w o' lam τ TrS ↔
      IsTriangulationQuantumTrace w o' lam τ (AlgHom.opComm.symm TrS) := by
  constructor
  · rintro ⟨ρ, trT, hρ, hval, hsq⟩
    refine ⟨ρ, AlgHom.opComm.symm trT, hρ, ?_, hsq⟩
    rw [Equiv.apply_symm_apply]
    exact isStatedQuantumTrace_self_iff.2 ⟨hρ.2.1, hval⟩
  · rintro ⟨θ, trT, hθ, htri, hsq⟩
    exact ⟨θ, AlgHom.opComm trT, hθ, (isStatedQuantumTrace_self_iff.1 htri).2, hsq⟩

end OtherForms

/-! ### The other Elementary Case -/

section ReturnArc

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **Elementary Case (b).**  An arc of the triangle from a side back to it, higher at its end
with the state `ε₁`, goes to the scalar `Skein.IsQuantumTrace.returnValue`. -/
theorem trS_return
    {TrS : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (hTrS : IsStatedQuantumTrace w o' τ τ TrS) {K : StatedSurfaceTangle (𝓡∂ 2) D}
    {p₁ p₂ : D × ℝ} {ε₁ ε₂ : ℤˣ} {k : Fin 3} {t₁ t₂ : ℝ}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (h₁ : τ.IsSidePoint () k t₁ p₁.1) (h₂ : τ.IsSidePoint () k t₂ p₂.1)
    (ht : t₁ < t₂) (hh : p₂.2 < p₁.2) :
    (TrS (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) =
      algebraMap R (ChekhovFock R w τ.side) (returnValue w ε₁ ε₂) := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_isQuantumTrace.{0, 0, 0} (R := R) w
  have hτ := (isStatedQuantumTrace_self_iff.1 hTrS).1
  rw [trS_mk_eq hTrS hTr hτ]
  exact hTr.2.2 _ _ Unit (Fin 3) τ hτ () (side_unit_injective τ) K _
    ⟨p₁, p₂, ε₁, ε₂, k, hK, Or.inr ⟨hh, ⟨t₁, t₂, h₁, h₂, ht⟩, rfl⟩⟩

/-- The returning arcs exist, and their values are `0` for equal states, `-w⁻⁵` for `(+, -)` and
`w⁻¹` for `(-, +)`, as in Theorem 11 of Bonahon and Wong. -/
theorem exists_returnArc_forall_trS (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () k (1 / 3) p₁.1 ∧
        triangle.IsSidePoint () k (2 / 3) p₂.1 ∧ p₂.2 < p₁.2 ∧
        ∀ TrS : (StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
            ↥(ChekhovFock.balanced w triangle.side),
          IsStatedQuantumTrace w IdealRealization.orientation triangle triangle TrS →
            (TrS (op (StatedSkein.mk _ R w⁻¹ K)) : ChekhovFock R w triangle.side) =
              algebraMap R (ChekhovFock R w triangle.side)
                (if ε₁ = ε₂ then 0 else if ε₁ = 1 then -((w⁻¹ ^ 5 : Rˣ) : R)
                 else ((w⁻¹ : Rˣ) : R)) := by
  obtain ⟨K, p₁, p₂, hK, s₁, s₂, hh, -⟩ := exists_isElementaryValue_return (R := R) w k ε₁ ε₂
  exact ⟨K, p₁, p₂, hK, s₁, s₂, hh, fun TrS hTrS => by
    rw [trS_return hTrS hK s₁ s₂ (by norm_num) hh, returnValue]⟩

end ReturnArc

/-! ### The state sums -/

section StateSums

variable {R : Type*} [CommRing R] {w : Rˣ} {S₁ S₂ S D : Type u}
  [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} [Fintype F₁] [Fintype F₂] [Fintype F]
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {T₁ : (StatedSkein o₁ R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam₁.side)}
  {T₂ : (StatedSkein o₂ R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam₂.side)}
  {T : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The state sum property.**  When two surfaces are glued, the value on a glued tangle is the
sum over compatible states of the products of the values on the parts. -/
theorem trS_stateSum (hT₁ : IsStatedQuantumTrace w o' lam₁ τ T₁)
    (hT₂ : IsStatedQuantumTrace w o' lam₂ τ T₂) (hT : IsStatedQuantumTrace w o' lam τ T)
    (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (hm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hp₁ : o₁.Preserves o G.map₁)
    (hm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hp₂ : o₂.Preserves o G.map₂)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂} (hK : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂) :
    G.chekhovFockHom w (T (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) =
      IsQuantumTrace.stateSum G.map₁ G.map₂
        (fun L => (T₁ (op (StatedSkein.mk o₁ R w⁻¹ L)) : ChekhovFock R w lam₁.side))
        (fun L => (T₂ (op (StatedSkein.mk o₂ R w⁻¹ L)) : ChekhovFock R w lam₂.side)) K := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_isQuantumTrace.{u, v, t} (R := R) w
  have key := hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam
    (isSmooth_of_isStatedQuantumTrace hT₁).1 (isSmooth_of_isStatedQuantumTrace hT₂).1
    (isSmooth_of_isStatedQuantumTrace hT).1 G hm₁ hp₁ hm₂ hp₂ K K₁ K₂ hK
  simpa only [← trS_mk_eq hT hTr (isSmooth_of_isStatedQuantumTrace hT).1,
    ← trS_mk_eq hT₁ hTr (isSmooth_of_isStatedQuantumTrace hT₁).1,
    ← trS_mk_eq hT₂ hTr (isSmooth_of_isStatedQuantumTrace hT₂).1] using key

/-- **The state sum property for a surface glued to itself.** -/
theorem trS_selfStateSum (hT₁ : IsStatedQuantumTrace w o' lam₁ τ T₁)
    (hT : IsStatedQuantumTrace w o' lam τ T)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hp : o₁.Preserves o G.map)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : StatedTangle.IsSelfGluing G.map K K₁) :
    G.balancedHom w (T (op (StatedSkein.mk o R w⁻¹ K))) =
      IsQuantumTrace.selfStateSum G.map (fun L => T₁ (op (StatedSkein.mk o₁ R w⁻¹ L))) K := by
  obtain ⟨Tr, hTr⟩ := IsQuantumTrace.exists_isQuantumTrace.{u, v, t} (R := R) w
  have key := hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam
    (isSmooth_of_isStatedQuantumTrace hT₁).1
    (isSmooth_of_isStatedQuantumTrace hT).1 G hm hp K K₁ hK
  simpa only [← trS_mk_eq hT hTr (isSmooth_of_isStatedQuantumTrace hT).1,
    ← trS_mk_eq hT₁ hTr (isSmooth_of_isStatedQuantumTrace hT₁).1] using key

end StateSums

/-! ### The triangle: equivariance, image and kernel -/

section TriangleIso

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}

/-- **Equivariance.**  Every stated tangle of the triangle goes to a multiple of the monomial
whose exponent at each edge is the sum of the states of the tangle on it. -/
theorem trS_exists_smul_monomial (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    (T : StatedSurfaceTangle (𝓡∂ 2) D) :
    ∃ c : R, (TrS (op (StatedSkein.mk o' R w⁻¹ T)) : ChekhovFock R w τ.side) =
      c • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e) :=
  IsStatedQuantumTrace.TriangleValues.exists_smul_monomial
    (isStatedQuantumTrace_self_iff.1 hTrS).1 (isStatedQuantumTrace_self_iff.1 hTrS).2 T

/-- The values on a corner with the states `(+, +)` and `(-, -)` are inverse to each other. -/
theorem trS_mk_pos_pos_mul_neg_neg (hTrS : IsStatedQuantumTrace w o' τ τ TrS)
    {K L : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ q₁ q₂ : D × ℝ} {k : Fin 3}
    (hK : K.IsVerticalArc p₁ p₂ 1 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (hL : L.IsVerticalArc q₁ q₂ (-1) (-1))
    (g₁ : q₁.1 ∈ τ.edgeSet (τ.side () (k + 1))) (g₂ : q₂.1 ∈ τ.edgeSet (τ.side () k)) :
    (TrS (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) *
      (TrS (op (StatedSkein.mk o' R w⁻¹ L)) : ChekhovFock R w τ.side) = 1 := by
  have hv := (isStatedQuantumTrace_self_iff.1 hTrS).2
  have eK := triangleValues_pos_pos hv hK h₁ h₂
  have eL := triangleValues_neg_neg hv hL g₁ g₂
  rw [eK, eL, ChekhovFock.monomial_mul_monomial]
  set a : Fin 3 → ℤ := fun e => if e = τ.side () (k + 2) then 0 else 1 with ha
  have hb : (fun e => if e = τ.side () (k + 2) then (0 : ℤ) else -1) = -a := by
    funext e
    simp only [ha, Pi.neg_apply]
    split_ifs <;> simp
  rw [hb, add_neg_cancel, map_neg]
  have h0 : Surface.edgeForm τ.side a a = 0 := by
    have := Surface.edgeForm_antisymm τ.side a a
    omega
  rw [h0, neg_zero, zpow_zero, Units.val_one, one_smul, ChekhovFock.monomial_zero]

/-- **The trace of the triangle is onto** its balanced Chekhov–Fock algebra. -/
theorem trS_surjective (hTrS : IsStatedQuantumTrace w o' τ τ TrS) :
    Function.Surjective TrS :=
  FurtherTheory.surjective_of_triangleValues (isStatedQuantumTrace_self_iff.1 hTrS).1
    (isStatedQuantumTrace_self_iff.1 hTrS).2

/-- **The kernel is the ideal of the bad arcs.**  With surjectivity: the reduced stated skein
algebra of the triangle is the balanced Chekhov–Fock algebra. -/
theorem trS_eq_zero_iff (hTrS : IsStatedQuantumTrace w o' τ τ TrS) (x : StatedSkein o' R w⁻¹) :
    TrS (op x) = 0 ↔ x ∈ TwoSidedIdeal.span {y : StatedSkein o' R w⁻¹ |
      ∃ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (k : Fin 3),
        K.IsVerticalArc p₁ p₂ (-1) 1 ∧ p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) ∧
          p₂.1 ∈ τ.edgeSet (τ.side () k) ∧ StatedSkein.mk o' R w⁻¹ K = y} := by
  obtain ⟨hτ, hv⟩ := isStatedQuantumTrace_self_iff.1 hTrS
  constructor
  · intro hx
    obtain ⟨g, hg, hgv⟩ := exists_algHom_unop_transposeOp_of_cornerValue TrS
      fun k ε ε' K p₁ p₂ hK h₁ h₂ => hv K p₁ p₂ ε ε' k hK h₁ h₂
    refine mem_of_apply_eq_zero_of_triangleValues hτ (T := g)
      (fun i K p₁ p₂ ε h₁ h₂ => triangleValues_of_cornerValue hgv i K p₁ p₂ ε h₁ h₂) _ ?_ ?_
    · intro i K p₁ p₂ hK h₁ h₂
      have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
      exact TwoSidedIdeal.subset_span ⟨K, p₁, p₂, i + 1, hK, h₁', h₂, rfl⟩
    · refine Subtype.ext ?_
      rw [hg, hx, ZeroMemClass.coe_zero, map_zero, unop_zero, ZeroMemClass.coe_zero]
  · intro hx
    let π : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced (R := R) w τ.side))ᵐᵒᵖ :=
      AlgHom.opComm.symm TrS
    have hle : TwoSidedIdeal.span {y : StatedSkein o' R w⁻¹ |
        ∃ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (k : Fin 3),
          K.IsVerticalArc p₁ p₂ (-1) 1 ∧ p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) ∧
            p₂.1 ∈ τ.edgeSet (τ.side () k) ∧ StatedSkein.mk o' R w⁻¹ K = y} ≤
        TwoSidedIdeal.ker π := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨K, p₁, p₂, k, hK, h₁, h₂, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact unop_injective (Subtype.ext (triangleValues_neg_pos hv hK h₁ h₂))
    exact congrArg unop ((TwoSidedIdeal.mem_ker _).1 (hle hx))

/-- **The side of the first state.**  A homomorphism on the triangle that kills the arcs from the
side `k + 1` to the side `k` with the states `(+, -)`, so with the two sides exchanged in the
value `0`, exists only if `w ^ 16 = 1`. -/
theorem pow_sixteen_eq_one_of_pos_neg_eq_zero (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (T : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side))
    (hT : ∀ (k : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ 1 (-1) → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) → T (op (StatedSkein.mk o' R w⁻¹ K)) = 0) :
    (w : R) ^ 16 = 1 := by
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ ()
    (side_unit_injective τ) R w⁻¹
  have h16 := congrArg (fun z => ((unop z : ↥(ChekhovFock.balanced w τ.side)) :
      ChekhovFock R w τ.side))
    (TriangleAlgebra.algebraMap_pow_sixteen_of_gen_pos_neg
      ((AlgHom.opComm.symm T).comp φ.toAlgHom) fun k => by
        obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k 1 (-1)
        refine unop_injective ?_
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          hφ k 1 (-1) K p₁ p₂ hK h₁ h₂, unop_zero]
        exact hT k K p₁ p₂ hK h₁ h₂)
  have h1 : algebraMap R (ChekhovFock R w τ.side) (((w⁻¹ ^ 16 : Rˣ) : R)) =
      algebraMap R (ChekhovFock R w τ.side) 1 := by
    rw [map_one]
    exact h16
  have h2 : w⁻¹ ^ 16 = 1 := Units.ext (QuantumTorus.algebraMap_injective h1)
  rw [inv_pow, inv_eq_one] at h2
  rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]

end TriangleIso


/-! ### The grading modulo two -/

section Grading

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The grading is kept.**  All exponents that occur in the value of one stated tangle are
congruent modulo two, whatever the states at the cuts. -/
theorem trS_grading (hTrS : IsStatedQuantumTrace w o' lam τ TrS)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ p : E → ℤ, ∀ k : E → ℤ,
      QuantumTorus.coeff w (Surface.edgeForm lam.side)
          (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) k ≠ 0 →
        ∀ e, k e ≡ p e [ZMOD 2] :=
  FurtherTheory.exists_forall_coeff_ne_zero_modEq hTrS K

end Grading

end Skein.ReducedTraceSanity
