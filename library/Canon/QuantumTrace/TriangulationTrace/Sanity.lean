/-
Tests of the quantum trace of a triangulated surface as a homomorphism of its stated skein
algebra.
-/
import Canon.QuantumTrace.TriangulationTrace
import Canon.QuantumTrace.ReducedTrace.Sanity
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.QuantumTrace.Unique.CollaredEmpty

/-!
# Tests of `Skein.IsTriangulationQuantumTrace`

* The link with `Skein.IsStatedQuantumTrace`: a homomorphism into the opposite of the balanced
  Chekhov–Fock algebra is the quantum trace exactly when the homomorphism on the opposite of the
  stated skein algebra that it gives is one.
* One triangle: the quantum trace of a triangle read on itself is a homomorphism with the values
  of the quantum trace of the triangle on the arcs around the corners, and every such
  homomorphism is the quantum trace; the arcs with states `(-, +)` are in its kernel, the other
  corner arcs are not.  A real corner arc of the ideal triangle has the value
  `w ^ (-ε₁ ε₂) Z_{k+1} ^ ε₁ Z_k ^ ε₂` in the generators of its two sides.
* The order of a product: the class of an arc stacked above another one goes to the product of
  the two values with the value of the lower arc on the left, in the algebra of Bonahon and
  Wong; real arcs in the ideal triangle with the two orders of the heights and their two values.
* The parameter: with real arcs of the ideal triangle, the values satisfy the state exchange
  relation for `r` exactly when `r = w⁻¹`.
* The orientation: the triangulations are smooth with positively oriented faces, and there is no
  quantum trace for the reversed orientation of the surface.
* The definition by the diagram: there is a quantum trace of the surface as soon as the tensor
  power of a quantum trace of the triangle sends the image of a triangular decomposition into
  the image of the balanced Chekhov–Fock algebra of the triangulation; over the zero ring every
  homomorphism is a quantum trace.
* The quantum trace exists and is unique: a smooth ideal triangulation of an oriented surface
  has exactly one quantum trace, and there is one only for smooth triangulations; two quantum
  traces of a triangulated surface are equal, with no hypothesis; the square of the definition
  commutes for every triangular decomposition and every quantum trace of the triangle.
  The ideal triangle, the square and every surface glued from finitely many triangles have
  exactly one quantum trace.
* No face and one face: for a triangulation without faces, of the empty surface, the only
  homomorphism is the quantum trace; over a nontrivial ring a triangle has a homomorphism that
  is not the quantum trace.
* The model triangle: the quantum trace does not depend on the ideal triangle on which the
  faces are read.  For two smooth ideal triangles, a homomorphism is the quantum trace read on
  one exactly when it is the quantum trace read on the other, and one homomorphism is the
  quantum trace read on every smooth ideal triangle; in particular the three edges of the
  triangle can be renamed through a permutation, for instance a rotation of the names.
* The square, a surface with two faces: the value of an arc around a corner of one face is that
  of the triangle, and the arc across the diagonal goes to the sum over the states at the
  diagonal.
* A homomorphism that is not the quantum trace: a quantum trace of the triangle followed by a
  conjugation.
-/

namespace Skein.TriangulationTraceSanity

open scoped Manifold ContDiff TensorProduct
open MulOpposite IsQuantumTrace QuantumTraceSanity ReducedTraceSanity Surface
  Surface.IdealTriangulation

universe u

/-! ### The link with the quantum trace on the opposite of the stated skein algebra -/

section Link

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The two forms of the quantum trace.**  A homomorphism `Tr` from the stated skein algebra
to the opposite of the balanced Chekhov–Fock algebra is the quantum trace of the triangulated
surface exactly when the homomorphism `x ↦ Tr x` from the opposite of the stated skein algebra
to the balanced Chekhov–Fock algebra is the quantum trace `Skein.IsStatedQuantumTrace`. -/
theorem isTriangulationQuantumTrace_iff
    {Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ} :
    IsTriangulationQuantumTrace w o' lam τ Tr ↔
      IsStatedQuantumTrace w o' lam τ (AlgHom.opComm Tr) := by
  constructor
  · rintro ⟨θ, trT, hθ, htri, hsq⟩
    exact ⟨θ, AlgHom.opComm trT, hθ, (isStatedQuantumTrace_self_iff.1 htri).2, hsq⟩
  · rintro ⟨ρ, trT, hρ, hval, hsq⟩
    refine ⟨ρ, AlgHom.opComm.symm trT, hρ, ?_, hsq⟩
    rw [Equiv.apply_symm_apply]
    exact isStatedQuantumTrace_self_iff.2 ⟨hρ.2.1, hval⟩

/-- Every quantum trace `Skein.IsStatedQuantumTrace`, read as a homomorphism from the stated
skein algebra to the opposite of the balanced Chekhov–Fock algebra, is the quantum trace of the
triangulated surface, and conversely. -/
theorem isTriangulationQuantumTrace_opComm_symm_iff
    {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)} :
    IsTriangulationQuantumTrace w o' lam τ (AlgHom.opComm.symm TrS) ↔
      IsStatedQuantumTrace w o' lam τ TrS := by
  rw [isTriangulationQuantumTrace_iff, Equiv.apply_symm_apply]

end Link

/-! ### One triangle -/

section Triangle

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {Tr : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w τ.side))ᵐᵒᵖ}
  {K K₁ K₂ : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ q₁ q₂ : D × ℝ} {ε₁ ε₂ δ₁ δ₂ : ℤˣ}
  {k l : Fin 3}

/-- **One triangle.**  For an ideal triangle read on itself nothing is cut: a homomorphism is
the quantum trace exactly when the triangle is smooth and positively oriented and the
homomorphism has the values of the quantum trace of the triangle on the arcs around the
corners. -/
theorem isTriangulationQuantumTrace_self_iff :
    IsTriangulationQuantumTrace w o' τ τ Tr ↔ τ.IsSmooth (𝓡∂ 2) o' ∧
      IsStatedQuantumTrace.TriangleValues w τ
        fun K => ((Tr (StatedSkein.mk o' R w⁻¹ K)).unop : ChekhovFock R w τ.side) :=
  isTriangulationQuantumTrace_iff.trans isStatedQuantumTrace_self_iff

/-- **The value of an arc around a corner.**  The quantum trace of an ideal triangle sends the
class of a vertical arc from a point of the side `k + 1`, with state `ε₁`, to a point of the
side `k`, with state `ε₂`, to `0` if `(ε₁, ε₂) = (-, +)` and else to the Weyl ordered monomial
`[Z_{k+1} ^ ε₁ Z_k ^ ε₂]`. -/
theorem apply_corner (hTr : IsTriangulationQuantumTrace w o' τ τ Tr)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    ((Tr (StatedSkein.mk o' R w⁻¹ K)).unop : ChekhovFock R w τ.side) =
      cornerValue w τ.side () k ε₁ ε₂ :=
  trS_corner (isTriangulationQuantumTrace_iff.1 hTr) hK h₁ h₂

/-- **The bad arcs are in the kernel.**  The quantum trace of an ideal triangle sends to `0` the
class of an arc around a corner whose states are `-` on the side `k + 1` and `+` on the side
`k`. -/
theorem apply_corner_neg_pos (hTr : IsTriangulationQuantumTrace w o' τ τ Tr)
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) : Tr (StatedSkein.mk o' R w⁻¹ K) = 0 :=
  unop_injective (trS_corner_neg_pos (isTriangulationQuantumTrace_iff.1 hTr) hK h₁ h₂)

/-- Over a nontrivial ring, the quantum trace of an ideal triangle does not send to `0` the
class of an arc around a corner with other states than `(-, +)`. -/
theorem apply_corner_ne_zero [Nontrivial R] (hTr : IsTriangulationQuantumTrace w o' τ τ Tr)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (h : ¬ (ε₁ = -1 ∧ ε₂ = 1)) :
    Tr (StatedSkein.mk o' R w⁻¹ K) ≠ 0 := fun e =>
  (trS_corner_ne_zero (isTriangulationQuantumTrace_iff.1 hTr) hK h₁ h₂ h).1
    (congrArg unop e)

/-- **The order of a product.**  Let `K₁` and `K₂` be arcs around corners of an ideal triangle.
The quantum trace of the triangle sends the class of `K₁` stacked above `K₂`, the product of the
classes of `K₁` and `K₂` in the stated skein algebra, to the product in the algebra of Bonahon
and Wong of the value of the lower arc `K₂`, on the left, and the value of the upper arc `K₁`,
on the right: in the opposite algebra this is the product of the values in the order of the
classes. -/
theorem apply_stack_corner (hTr : IsTriangulationQuantumTrace w o' τ τ Tr)
    (hK₁ : K₁.IsVerticalArc p₁ p₂ ε₁ ε₂) (h₁ : p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)))
    (h₂ : p₂.1 ∈ τ.edgeSet (τ.side () k)) (hK₂ : K₂.IsVerticalArc q₁ q₂ δ₁ δ₂)
    (h₃ : q₁.1 ∈ τ.edgeSet (τ.side () (l + 1))) (h₄ : q₂.1 ∈ τ.edgeSet (τ.side () l)) :
    ((Tr (StatedSkein.mk o' R w⁻¹ (K₁.stack K₂))).unop : ChekhovFock R w τ.side) =
      cornerValue w τ.side () l δ₁ δ₂ * cornerValue w τ.side () k ε₁ ε₂ :=
  trS_stack_corner (isTriangulationQuantumTrace_iff.1 hTr) hK₁ h₁ h₂ hK₂ h₃ h₄

end Triangle

/-! ### The orientation -/

section Orientation

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The triangulations are smooth.**  A quantum trace is attached to smooth triangulations of
the surface and of the triangle whose faces are positively oriented. -/
theorem isSmooth_of_isTriangulationQuantumTrace
    {Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ}
    (hTr : IsTriangulationQuantumTrace w o' lam τ Tr) :
    lam.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' :=
  isSmooth_of_isStatedQuantumTrace (isTriangulationQuantumTrace_iff.1 hTr)

/-- **The orientation matters.**  For the reversed orientation of the surface there is no
quantum trace: the faces of the triangulation are then negatively oriented. -/
theorem not_isTriangulationQuantumTrace_neg [Nonempty F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (TrN : StatedSkein (-o) R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ) :
    ¬ IsTriangulationQuantumTrace w o' lam τ TrN := fun hTr =>
  not_isStatedQuantumTrace_neg h _ (isTriangulationQuantumTrace_iff.1 hTr)

end Orientation

/-! ### The definition by the diagram, and the zero ring -/

section Unique

/-- The tensor power of a linear map that reverses products reverses products. -/
theorem piTensorProduct_map_mul_of_anti {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] (g : A →ₗ[R] B)
    (hg : ∀ a b, g (a * b) = g b * g a) (x y : ⨂[R] _ : ι, A) :
    PiTensorProduct.map (fun _ => g) (x * y) =
      PiTensorProduct.map (fun _ => g) y * PiTensorProduct.map (fun _ => g) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s b =>
      rw [PiTensorProduct.smul_tprod_mul_smul_tprod, map_smul, map_smul, map_smul,
        PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
        PiTensorProduct.smul_tprod_mul_smul_tprod, mul_comm r s]
      exact congrArg _ (congrArg _ (funext fun i => hg (a i) (b i)))
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The definition by the diagram.**  Let `θ` be a triangular decomposition of the surface and
`trT` a quantum trace of the triangle.  If the tensor power of `trT` sends the image of `θ` into
the image of the balanced Chekhov–Fock algebra of the triangulation in the tensor power of that
of the triangle, then the triangulated surface has a quantum trace: the map that the diagram
defines is a homomorphism of algebras to the opposite of the balanced Chekhov–Fock algebra. -/
theorem exists_isTriangulationQuantumTrace_of_mem_range
    {θ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    {trT : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w τ.side))ᵐᵒᵖ}
    (hθ : IsTriangularDecomposition lam τ θ) (ht : IsTriangulationQuantumTrace w o' τ τ trT)
    (hr : ∀ x, PiTensorProduct.map
        (fun _ => (opLinearEquiv R).symm.toLinearMap ∘ₗ trT.toLinearMap) (θ x) ∈
      Set.range (IsStatedQuantumTrace.faceHom w lam τ)) :
    ∃ Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w o' lam τ Tr := by
  choose f hf using hr
  have hinj := faceHom_injective (R := R) (w := w) (lam := lam) (τ := τ)
  set g : StatedSkein o' R w⁻¹ →ₗ[R] ↥(ChekhovFock.balanced (R := R) w τ.side) :=
    (opLinearEquiv R).symm.toLinearMap ∘ₗ trT.toLinearMap with hg
  have hmul : ∀ a b, g (a * b) = g b * g a := fun a b => by
    simp only [hg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_mul]
    rfl
  have hone : g 1 = 1 := by
    simp only [hg, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      AlgHom.toLinearMap_apply, map_one]
    rfl
  let L : StatedSkein o R w⁻¹ →ₗ[R] (↥(ChekhovFock.balanced (R := R) w lam.side))ᵐᵒᵖ :=
    { toFun := fun x => op (f x)
      map_add' := fun x y => by
        rw [← op_add]
        refine congrArg op (hinj ?_)
        rw [hf, map_add, map_add, map_add, hf, hf]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← op_smul]
        refine congrArg op (hinj ?_)
        rw [hf, map_smul, map_smul, map_smul, hf] }
  refine ⟨AlgHom.ofLinearMap L ?_ fun x y => ?_, θ, trT, hθ,
    isTriangulationQuantumTrace_iff.1 ht, fun x => hf x⟩
  · change op (f 1) = 1
    rw [← op_one]
    refine congrArg op (hinj ?_)
    rw [hf, map_one θ, map_one (IsStatedQuantumTrace.faceHom w lam τ)]
    exact (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun _ => hone))
  · change op (f (x * y)) = op (f x) * op (f y)
    rw [← op_mul]
    refine congrArg op (hinj ?_)
    rw [hf, map_mul θ, piTensorProduct_map_mul_of_anti g hmul,
      map_mul (IsStatedQuantumTrace.faceHom w lam τ), hf, hf]

/-- **The zero ring.**  Over the zero ring all the algebras are zero: every homomorphism from
the stated skein algebra of a surface that has a triangular decomposition is the quantum
trace. -/
theorem isTriangulationQuantumTrace_of_subsingleton [Subsingleton R]
    {θ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    (hθ : IsTriangularDecomposition lam τ θ)
    (Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ) :
    IsTriangulationQuantumTrace w o' lam τ Tr := by
  have hB : Subsingleton (↥(ChekhovFock.balanced (R := R) w τ.side))ᵐᵒᵖ :=
    Module.subsingleton R _
  have hC : Subsingleton (ChekhovFock R w τ.side) := Module.subsingleton R _
  have hT : Subsingleton (⨂[R] _ : F, ↥(ChekhovFock.balanced (R := R) w τ.side)) :=
    Module.subsingleton R _
  refine ⟨θ, AlgHom.ofLinearMap 0 (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _,
    hθ, isStatedQuantumTrace_self_iff.2 ⟨hθ.2.1, fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
    fun _ => Subsingleton.elim _ _⟩

end Unique

/-! ### The quantum trace exists -/

section Exists

variable {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  [Fintype F] {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace exists and is unique.**  A smooth ideal triangulation of an oriented
surface, its faces being read on a smooth ideal triangle, has exactly one quantum trace. -/
theorem existsUnique_isTriangulationQuantumTrace (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w o' lam τ Tr := by
  obtain ⟨TrS, hTrS, huniq⟩ := existsUnique_isStatedQuantumTrace (R := R) w hτ h
  refine ⟨AlgHom.opComm.symm TrS, isTriangulationQuantumTrace_opComm_symm_iff.2 hTrS,
    fun Tr hTr => ?_⟩
  rw [← huniq _ (isTriangulationQuantumTrace_iff.1 hTr), Equiv.symm_apply_apply]

variable {w} in
/-- **The quantum trace is unique.**  Two quantum traces of a triangulated surface are equal,
with no hypothesis on the triangular decomposition or on the quantum trace of the triangle: the
definition asks for some decomposition `θ` and some quantum trace `trT` of the triangle, and the
homomorphism does not depend on them. -/
theorem eq_of_isTriangulationQuantumTrace
    {Tr Tr' : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ}
    (h : IsTriangulationQuantumTrace w o' lam τ Tr)
    (h' : IsTriangulationQuantumTrace w o' lam τ Tr') : Tr = Tr' :=
  have hs := isSmooth_of_isTriangulationQuantumTrace h
  (existsUnique_isTriangulationQuantumTrace w hs.2 hs.1).unique h h'

/-- **Exactly the smooth triangulations have a quantum trace.**  There is a quantum trace of the
triangulated surface, read on the triangle, if and only if the triangulation of the surface and
that of the triangle are smooth with positively oriented faces. -/
theorem exists_isTriangulationQuantumTrace_iff :
    (∃ Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w o' lam τ Tr) ↔
        lam.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' :=
  ⟨fun ⟨_, hTr⟩ => isSmooth_of_isTriangulationQuantumTrace hTr,
    fun h => (existsUnique_isTriangulationQuantumTrace w h.2 h.1).exists⟩

variable {w} in
/-- **The choices do not matter.**  The square of the definition of the quantum trace commutes
for every triangular decomposition `θ` of the surface and every quantum trace `trT` of the
triangle, not only for one: the embedding of the balanced Chekhov–Fock algebra in the tensor
power over the faces sends `Tr x` to the image of `θ x` under the tensor power of `trT`. -/
theorem faceHom_apply_of_isTriangulationQuantumTrace
    {Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ}
    (hTr : IsTriangulationQuantumTrace w o' lam τ Tr)
    {θ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    (hθ : IsTriangularDecomposition lam τ θ)
    {trT : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w τ.side))ᵐᵒᵖ}
    (ht : IsTriangulationQuantumTrace w o' τ τ trT) (x : StatedSkein o R w⁻¹) :
    IsStatedQuantumTrace.faceHom w lam τ (Tr x).unop =
      PiTensorProduct.map (fun _ => (opLinearEquiv R).symm.toLinearMap ∘ₗ trT.toLinearMap)
        (θ x) := by
  obtain ⟨θ', trT', hθ', ht', hsq⟩ := hTr
  obtain rfl := hθ'.eq hθ
  obtain rfl := (existsUnique_isTriangulationQuantumTrace (R := R) w hθ'.2.1 hθ'.2.1).unique
    (isTriangulationQuantumTrace_iff.2 ht') ht
  exact hsq x

variable {w} in
/-- **No face.**  The surface of a triangulation without faces is empty: its only stated tangle
is the empty one and its stated skein algebra consists of the scalars, so that there is only one
homomorphism of algebras from it, and this one is the quantum trace. -/
theorem isTriangulationQuantumTrace_of_isEmpty [IsEmpty F] (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ) :
    IsTriangulationQuantumTrace w o' lam τ Tr := by
  have hS : IsEmpty S := lam.isEmpty_of_isEmpty
  have hlam : lam.IsSmooth (𝓡∂ 2) o := ⟨finrank_euclideanSpace_fin, fun f => isEmptyElim f⟩
  obtain ⟨Tr₀, hTr₀, -⟩ := existsUnique_isTriangulationQuantumTrace (R := R) w hτ hlam
  have hTr : Tr = Tr₀ := StatedSkein.algHom_ext o R w⁻¹ fun T => by
    have hT : T = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ :=
      Subtype.ext (Subsingleton.elim _ _)
    rw [hT, ← StatedSkein.one_def, map_one, map_one]
  rw [hTr]
  exact hTr₀

/-- **Not every homomorphism is the quantum trace.**  Over a nontrivial ring, a smooth ideal
triangle has a homomorphism of algebras, from its stated skein algebra to the opposite of its
balanced Chekhov–Fock algebra, which is not the quantum trace: the quantum trace followed by
the inversion of the generators gives the arcs around the corners other values. -/
theorem exists_not_isTriangulationQuantumTrace [Nontrivial R] (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃ Tr : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w τ.side))ᵐᵒᵖ,
      ¬ IsTriangulationQuantumTrace w o' τ τ Tr := by
  obtain ⟨t, K, p₁, p₂, hK, h₁, h₂, hne⟩ :=
    IsStatedQuantumTrace.exists_apply_ne_cornerValue (R := R) w hτ 0
  exact ⟨AlgHom.opComm.symm t, fun hTr => hne (apply_corner hTr hK h₁ h₂)⟩

end Exists

/-! ### The model triangle -/

section Edges

variable {R : Type*} [CommRing R] {D D' : Type*} [TopologicalSpace D] [TopologicalSpace D']
  {τ : IdealTriangulation D Unit (Fin 3)} {τ' : IdealTriangulation D' Unit (Fin 3)}
  {σ : Equiv.Perm (Fin 3)}

/-- The edges of two ideal triangles are matched side by side: a permutation of the three names
sends the edge of every side of the first triangle to the edge of the same side of the
second. -/
theorem exists_perm_side_eq (τ : IdealTriangulation D Unit (Fin 3))
    (τ' : IdealTriangulation D' Unit (Fin 3)) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ f i, τ'.side f i = σ (τ.side f i) := by
  have hb : Function.Bijective (τ.side ()) :=
    ⟨side_unit_injective τ, Finite.injective_iff_surjective.1 (side_unit_injective τ)⟩
  have hb' : Function.Bijective (τ'.side ()) :=
    ⟨side_unit_injective τ', Finite.injective_iff_surjective.1 (side_unit_injective τ')⟩
  refine ⟨(Equiv.ofBijective _ hb).symm.trans (Equiv.ofBijective _ hb'), fun f i => ?_⟩
  rw [Equiv.trans_apply]
  exact congrArg _ ((Equiv.ofBijective _ hb).symm_apply_apply i).symm

/-- A map between two ideal triangles which matches their faces point by point sends the edge of
every side to the edge of the same side. -/
theorem mem_edgeSet_of_faceMap_eq {k : D' → D}
    (hkf : ∀ x, k (τ'.faceMap () x) = τ.faceMap () x) {i : Fin 3} {y : D'}
    (hy : y ∈ τ'.edgeSet (τ'.side () i)) : k y ∈ τ.edgeSet (τ.side () i) := by
  obtain ⟨f, l, x, he, hx, rfl⟩ := hy
  obtain rfl : l = i := side_unit_injective τ' he
  exact ⟨(), l, x, rfl, hx, (hkf x).symm⟩

/-- **The balanced Chekhov–Fock algebras of two triangles.**  Let `σ` send the edge of every
side of the ideal triangle `τ` to the edge of the same side of the ideal triangle `τ'`.  There
is a homomorphism of algebras from the balanced Chekhov–Fock algebra of `τ` to that of `τ'`
which sends the Weyl ordered monomial with balanced exponent `k` to the one with exponent
`k ∘ σ⁻¹`: the generator of the edge of a side goes to the generator of the edge of the same
side. -/
theorem exists_algHom_balanced_of_side_eq (w : Rˣ) (hσ : ∀ f i, τ'.side f i = σ (τ.side f i)) :
    ∃ Ψ : ChekhovFock.balanced (R := R) w τ.side →ₐ[R] ChekhovFock.balanced (R := R) w τ'.side,
      ∀ (k : Fin 3 → ℤ) (hk : k ∈ balancedExponents τ.side),
        (Ψ ⟨ChekhovFock.monomial w τ.side k, ChekhovFock.monomial_mem_balanced w τ.side hk⟩ :
          ChekhovFock R w τ'.side) = ChekhovFock.monomial w τ'.side fun e => k (σ.symm e) := by
  let φ : balancedExponents τ.side →+ balancedExponents τ'.side :=
    { toFun := fun k => ⟨fun e => (k : Fin 3 → ℤ) (σ.symm e), fun f => by
        simpa only [hσ, Equiv.symm_apply_apply] using k.2 f⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : ∀ a b : balancedExponents τ.side,
      (((edgeForm τ'.side).compl₂ (balancedExponents τ'.side).subtype).comp
        (balancedExponents τ'.side).subtype) (φ a) (φ b) =
      (((edgeForm τ.side).compl₂ (balancedExponents τ.side).subtype).comp
        (balancedExponents τ.side).subtype) a b := by
    intro a b
    change edgeForm τ'.side (fun e => (a : Fin 3 → ℤ) (σ.symm e))
      (fun e => (b : Fin 3 → ℤ) (σ.symm e)) = edgeForm τ.side a b
    rw [edgeForm_apply, edgeForm_apply]
    simp only [hσ, Equiv.symm_apply_apply]
  refine ⟨((ChekhovFock.balancedEquiv (R := R) w τ'.side).toAlgHom.comp
    (QuantumTorus.map φ hφ)).comp (ChekhovFock.balancedEquiv (R := R) w τ.side).symm.toAlgHom,
    fun k hk => ?_⟩
  have h : (⟨ChekhovFock.monomial w τ.side k, ChekhovFock.monomial_mem_balanced w τ.side hk⟩ :
      ChekhovFock.balanced (R := R) w τ.side) =
      ChekhovFock.balancedEquiv w τ.side (QuantumTorus.e w _ ⟨k, hk⟩) :=
    Subtype.ext (ChekhovFock.coe_balancedEquiv_e w τ.side ⟨k, hk⟩).symm
  rw [h]
  change (ChekhovFock.balancedEquiv w τ'.side (QuantumTorus.map φ hφ
    ((ChekhovFock.balancedEquiv w τ.side).symm
      (ChekhovFock.balancedEquiv w τ.side (QuantumTorus.e w _ ⟨k, hk⟩)))) :
        ChekhovFock R w τ'.side) = _
  rw [AlgEquiv.symm_apply_apply, QuantumTorus.map_e, ChekhovFock.coe_balancedEquiv_e]
  rfl

/-- A homomorphism of the balanced Chekhov–Fock algebras of two triangles which matches the
edges side by side sends the value of the quantum trace of the triangle `τ` on an arc around a
corner to the value of the quantum trace of the triangle `τ'` on an arc around the same corner
with the same states. -/
theorem coe_apply_eq_cornerValue_of_side_eq {w : Rˣ}
    (hσ : ∀ f i, τ'.side f i = σ (τ.side f i))
    {Ψ : ChekhovFock.balanced (R := R) w τ.side →ₐ[R] ChekhovFock.balanced (R := R) w τ'.side}
    (hΨ : ∀ (k : Fin 3 → ℤ) (hk : k ∈ balancedExponents τ.side),
      (Ψ ⟨ChekhovFock.monomial w τ.side k, ChekhovFock.monomial_mem_balanced w τ.side hk⟩ :
        ChekhovFock R w τ'.side) = ChekhovFock.monomial w τ'.side fun e => k (σ.symm e))
    {x : ChekhovFock.balanced (R := R) w τ.side} {i : Fin 3} {ε₁ ε₂ : ℤˣ}
    (hx : (x : ChekhovFock R w τ.side) = cornerValue w τ.side () i ε₁ ε₂) :
    (Ψ x : ChekhovFock R w τ'.side) = cornerValue w τ'.side () i ε₁ ε₂ := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (ChekhovFock R w τ'.side) := Module.subsingleton R _
    exact Subsingleton.elim _ _
  by_cases hε : ε₁ = -1 ∧ ε₂ = 1
  · rw [cornerValue, if_pos hε] at hx ⊢
    have h0 : x = 0 := Subtype.ext hx
    rw [h0, map_zero]
    rfl
  · rw [cornerValue, if_neg hε] at hx ⊢
    have key : ∀ a : Fin 3 → ℤ, (x : ChekhovFock R w τ.side) = ChekhovFock.monomial w τ.side a →
        (Ψ x : ChekhovFock R w τ'.side) =
          ChekhovFock.monomial w τ'.side fun e => a (σ.symm e) := by
      intro a ha
      have hab : a ∈ balancedExponents τ.side :=
        (ChekhovFock.monomial_mem_balanced_iff (R := R) w τ.side).1 (ha ▸ x.2)
      have hx' : x =
          ⟨ChekhovFock.monomial w τ.side a, ChekhovFock.monomial_mem_balanced w τ.side hab⟩ :=
        Subtype.ext ha
      rw [hx', hΨ _ hab]
    rw [key _ hx]
    refine congrArg (ChekhovFock.monomial w τ'.side) (funext fun e => ?_)
    simp only [Pi.add_apply, Pi.single_apply, hσ, Equiv.symm_apply_eq]
    split_ifs <;> rfl

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-- **The embedding for another triangle.**  Let `Ψ` be a homomorphism of the balanced
Chekhov–Fock algebras of the triangles `τ` and `τ'` which matches the edges side by side.  The
embedding of the balanced Chekhov–Fock algebra of the triangulation `lam` in the tensor power,
over the faces, of that of `τ'` is the embedding for `τ` followed by the tensor power of
`Ψ`. -/
theorem faceHom_eq_map_of_side_eq (w : Rˣ) (lam : IdealTriangulation S F E)
    (hσ : ∀ f i, τ'.side f i = σ (τ.side f i))
    {Ψ : ChekhovFock.balanced (R := R) w τ.side →ₐ[R] ChekhovFock.balanced (R := R) w τ'.side}
    (hΨ : ∀ (k : Fin 3 → ℤ) (hk : k ∈ balancedExponents τ.side),
      (Ψ ⟨ChekhovFock.monomial w τ.side k, ChekhovFock.monomial_mem_balanced w τ.side hk⟩ :
        ChekhovFock R w τ'.side) = ChekhovFock.monomial w τ'.side fun e => k (σ.symm e))
    (x : ChekhovFock.balanced (R := R) w lam.side) :
    IsStatedQuantumTrace.faceHom w lam τ' x =
      PiTensorProduct.map (fun _ : F => Ψ.toLinearMap)
        (IsStatedQuantumTrace.faceHom w lam τ x) := by
  have hsurj : Function.Surjective (τ.side ()) :=
    Finite.injective_iff_surjective.1 (side_unit_injective τ)
  have hinv : ∀ e : Fin 3, Function.invFun (τ'.side ()) e =
      Function.invFun (τ.side ()) (σ.symm e) := by
    intro e
    have h2 : τ'.side () (Function.invFun (τ.side ()) (σ.symm e)) = e := by
      rw [hσ, Function.invFun_eq (hsurj _), Equiv.apply_symm_apply]
    exact side_unit_injective τ' ((Function.invFun_eq ⟨_, h2⟩).trans h2.symm)
  have he : ∀ k : balancedExponents lam.side,
      ChekhovFock.balancedEquiv (R := R) w lam.side (QuantumTorus.e w _ k) =
        ⟨ChekhovFock.monomial w lam.side k, ChekhovFock.monomial_mem_balanced w lam.side k.2⟩ :=
    fun k => Subtype.ext (ChekhovFock.coe_balancedEquiv_e w lam.side k)
  have key : (IsStatedQuantumTrace.faceHom w lam τ').toLinearMap ∘ₗ
        (ChekhovFock.balancedEquiv (R := R) w lam.side).toLinearMap =
      (PiTensorProduct.map fun _ : F => Ψ.toLinearMap) ∘ₗ
        (IsStatedQuantumTrace.faceHom w lam τ).toLinearMap ∘ₗ
          (ChekhovFock.balancedEquiv (R := R) w lam.side).toLinearMap := by
    refine QuantumTorus.linearMap_ext fun k => ?_
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply]
    rw [he, IsStatedQuantumTrace.faceHom_monomial w lam τ' k.2,
      IsStatedQuantumTrace.faceHom_monomial w lam τ k.2, PiTensorProduct.map_tprod]
    refine congrArg (PiTensorProduct.tprod R) (funext fun f => Subtype.ext ?_)
    rw [AlgHom.toLinearMap_apply, hΨ _ (IsStatedQuantumTrace.faceWeight lam τ f ⟨k, k.2⟩).2]
    refine congrArg (ChekhovFock.monomial w τ'.side) (funext fun e => ?_)
    simp only [IsStatedQuantumTrace.faceWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hinv]
  have hx := congrArg (fun L => L ((ChekhovFock.balancedEquiv (R := R) w lam.side).symm x)) key
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.apply_symm_apply] using hx

end Edges

section Model

variable {R : Type*} [CommRing R] {w : Rˣ} {S D D' : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [TopologicalSpace D']
  [ChartedSpace (EuclideanHalfSpace 2) D'] [IsManifold (𝓡∂ 2) ∞ D']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {o'' : Manifold.Orientation (𝓡∂ 2) D'} {F E : Type*} [Fintype F]
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {τ' : IdealTriangulation D' Unit (Fin 3)}

/-- **The triangular decompositions read on two triangles.**  Let the ideal triangles `(D, τ)`
and `(D', τ')` be related by a pair of inverse embeddings of marked surfaces `j` and `k` which
match their faces, and let `Φ` be a linear map of their stated skein algebras which sends the
class of every stated tangle to the class of its image under `j`.  A triangular decomposition
for `lam` read on `τ'` is one read on `τ` followed by the tensor power of `Φ`: a stated tangle
transverse to all the interior edges has the same lifts to the faces, read on either
triangle. -/
theorem isTriangularDecomposition_apply_eq_map {r : Rˣ}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
    {ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o'' R r}
    (hρ : IsTriangularDecomposition lam τ ρ) (hρ' : IsTriangularDecomposition lam τ' ρ')
    {j : D → D'} {k : D' → D} (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : IsMarkedEmbedding o' o'' ((𝓡∂ 2).boundary D) ((𝓡∂ 2).boundary D') j)
    (hk : IsMarkedEmbedding o'' o' ((𝓡∂ 2).boundary D') ((𝓡∂ 2).boundary D) k)
    (hkf : ∀ x, k (τ'.faceMap () x) = τ.faceMap () x)
    {Φ : StatedSkein o' R r →ₗ[R] StatedSkein o'' R r}
    (hΦ : ∀ T, Φ (StatedSkein.mk o' R r T) = StatedSkein.mk o'' R r (T.mapEmbedding hj))
    (x : StatedSkein o R r) :
    ρ' x = PiTensorProduct.map (fun _ : F => Φ) (ρ x) := by
  obtain ⟨h, -, χ, hχ, -, hsum⟩ := hρ
  obtain ⟨-, -, χ', hχ', -, hsum'⟩ := hρ'
  have hχk : lam.IsFaceMapFamily τ' (fun f y => χ f (k y)) := fun f x => by
    change χ f (k (τ'.faceMap () x)) = lam.faceMap f x
    rw [hkf]
    exact hχ f x
  obtain rfl := hχ'.eq hχk
  have key : ρ'.toLinearMap = PiTensorProduct.map (fun _ : F => Φ) ∘ₗ ρ.toLinearMap := by
    refine LinearMap.ext_on (StatedSkein.span_range_mk o R r) ?_
    rintro _ ⟨K, rfl⟩
    obtain ⟨K', hKK', hK'⟩ :=
      StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
    have hK₁ := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK'
    have hK₂ := (StatedTangle.isJointlyVerticallyTransverse_congr hχk.range_cut).2 hK'
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    have hfin : (IsTriangularDecomposition.lifts χ K').Finite :=
      StatedTangle.finite_setOf_isFaceLift χ K'
    rw [StatedSkein.mk_eq_of_isotopic hKK', hsum K' hK₁, hsum' K' hK₂]
    refine Eq.trans ?_ (AddMonoidHom.map_finsum_mem _
      (PiTensorProduct.map fun _ : F => Φ).toAddMonoidHom hfin).symm
    simp only [LinearMap.toAddMonoidHom_coe, PiTensorProduct.map_tprod, hΦ]
    symm
    refine finsum_mem_eq_of_bijOn (fun T₀ f => (T₀ f).mapEmbedding hj) ⟨?_, ?_, ?_⟩
      (fun T₀ _ => rfl)
    · rintro T₀ ⟨hB, hE, hG⟩
      refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩
      · rw [StatedTangle.mapEmbedding_fst_eq_preimage hj h2 h1, hB f]
        rfl
      · rw [StatedTangle.mapEmbedding_snd_eq_preimage hj h2 h1]
        exact hE f l (k p.1, p.2) hp
      · rw [StatedTangle.mapEmbedding_snd_eq_preimage hj h2 h1,
          StatedTangle.mapEmbedding_snd_eq_preimage hj h2 h1]
        exact hG f g l (k p.1, p.2) (k q.1, q.2) hpq hh
    · intro T₀ _ T₁ _ hT
      funext f
      have := congrArg (fun Q => (Q f).mapEmbedding hk) hT
      simpa only [StatedTangle.mapEmbedding_mapEmbedding hj hk h1] using this
    · rintro T₀' ⟨hB, hE, hG⟩
      refine ⟨fun f => (T₀' f).mapEmbedding hk,
        ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hpq hh => ?_⟩, ?_⟩
      · rw [StatedTangle.mapEmbedding_fst_eq_preimage hk h1 h2, hB f]
        ext p
        change (χ f (k (j p.1)), p.2) ∈ K'.1.1 ↔ (χ f p.1, p.2) ∈ K'.1.1
        rw [h1]
      · rw [StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2]
        have hp' : χ f (k (j p.1)) ∈ (𝓡∂ 2).boundary S := by rwa [h1]
        have := hE f l (j p.1, p.2) hp'
        simp only [h1] at this
        exact this
      · rw [StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2,
          StatedTangle.mapEmbedding_snd_eq_preimage hk h1 h2]
        exact hG f g l (j p.1, p.2) (j q.1, q.2) (by simpa only [h1] using hpq) hh
      · funext f
        exact StatedTangle.mapEmbedding_mapEmbedding hk hj h2 _
  exact LinearMap.congr_fun key x

/-- A quantum trace of the triangulated surface, on the opposite of its stated skein algebra,
with the faces read on the ideal triangle `τ` is one with the faces read on any smooth ideal
triangle `τ'`: a diffeomorphism of the two triangles which matches their faces carries the
triangular decomposition, the quantum trace of the triangle and the embedding of the balanced
Chekhov–Fock algebra for `τ` to those for `τ'`. -/
theorem isStatedQuantumTrace_of_isSmooth (hτ' : τ'.IsSmooth (𝓡∂ 2) o'')
    {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}
    (h : IsStatedQuantumTrace w o' lam τ TrS) : IsStatedQuantumTrace w o'' lam τ' TrS := by
  obtain ⟨ρ, trT, hρ, hval, hsq⟩ := h
  obtain ⟨j, k, h1, h2, hj, hk, -, hkf⟩ := exists_markedEmbedding_pair hρ.2.1 hτ' ()
    (side_unit_injective τ) () (side_unit_injective τ')
  obtain ⟨Φ, hΦ, hΦ'⟩ := StatedSkein.exists_algEquiv_mapEmbedding hj hk h1 h2 R w⁻¹
  obtain ⟨σ, hσ⟩ := exists_perm_side_eq τ τ'
  obtain ⟨Ψ, hΨ⟩ := exists_algHom_balanced_of_side_eq (R := R) w hσ
  obtain ⟨ρ', hρ'⟩ := exists_isTriangularDecomposition_of_isSmooth (F := F) R w⁻¹ hτ' hρ.1
  refine ⟨ρ', (Ψ.comp trT).comp (AlgEquiv.op Φ.symm).toAlgHom, hρ', ?_, fun x => ?_⟩
  · intro K p₁ p₂ ε₁ ε₂ i hK h₁ h₂
    have hv := hval _ _ _ ε₁ ε₂ i (StatedTangle.IsVerticalArc.mapEmbedding hk hK)
      (mem_edgeSet_of_faceMap_eq hkf h₁) (mem_edgeSet_of_faceMap_eq hkf h₂)
    have hΨv := coe_apply_eq_cornerValue_of_side_eq hσ hΨ hv
    rw [← hΦ'] at hΨv
    exact hΨv
  · rw [faceHom_eq_map_of_side_eq w lam hσ hΨ, hsq x,
      isTriangularDecomposition_apply_eq_map hρ hρ' h1 h2 hj hk hkf
        (Φ := Φ.toLinearMap) hΦ x,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    refine congrArg (fun L => PiTensorProduct.map L (ρ x))
      (funext fun _ => LinearMap.ext fun y => ?_)
    change Ψ (trT (op y)) = Ψ (trT (op (Φ.symm (Φ y))))
    rw [AlgEquiv.symm_apply_apply]

/-- **The model triangle does not matter.**  Let `(D, τ)` and `(D', τ')` be two smooth ideal
triangles with their orientations, for instance one triangle with two parametrisations of its
face.  A homomorphism is the quantum trace of the triangulated surface with the faces read on
`τ'` exactly when it is the quantum trace with the faces read on `τ`. -/
theorem isTriangulationQuantumTrace_iff_of_isSmooth (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hτ' : τ'.IsSmooth (𝓡∂ 2) o'')
    {Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ} :
    IsTriangulationQuantumTrace w o'' lam τ' Tr ↔ IsTriangulationQuantumTrace w o' lam τ Tr :=
  ⟨fun h => isTriangulationQuantumTrace_iff.2
      (isStatedQuantumTrace_of_isSmooth hτ (isTriangulationQuantumTrace_iff.1 h)),
    fun h => isTriangulationQuantumTrace_iff.2
      (isStatedQuantumTrace_of_isSmooth hτ' (isTriangulationQuantumTrace_iff.1 h))⟩

/-- **The names of the edges of the model triangle do not matter.**  Let the three edges of the
ideal triangle `τ`, on which the faces of the triangulation are read, be renamed through a
permutation `σ` of the names, for instance the rotation `0 ↦ 1 ↦ 2 ↦ 0`.  A homomorphism is the
quantum trace of the triangulated surface read on the triangle with the renamed edges exactly
when it is the quantum trace read on `τ`. -/
theorem isTriangulationQuantumTrace_relabel_iff (σ : Equiv.Perm (Fin 3))
    {Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ} :
    IsTriangulationQuantumTrace w o' lam (τ.relabel σ) Tr ↔
      IsTriangulationQuantumTrace w o' lam τ Tr :=
  ⟨fun h =>
      have hτ : τ.IsSmooth (𝓡∂ 2) o' := (isSmooth_of_isTriangulationQuantumTrace h).2
      (isTriangulationQuantumTrace_iff_of_isSmooth (τ' := τ.relabel σ) hτ hτ).1 h,
    fun h =>
      have hτ : τ.IsSmooth (𝓡∂ 2) o' := (isSmooth_of_isTriangulationQuantumTrace h).2
      (isTriangulationQuantumTrace_iff_of_isSmooth (τ' := τ.relabel σ) hτ hτ).2 h⟩

/-- **One quantum trace for all triangles.**  A smooth ideal triangulation of an oriented
surface has exactly one homomorphism which is its quantum trace with the faces read on every
smooth ideal triangle, with every orientation for which that triangle is smooth; one smooth
ideal triangle `τ` is given. -/
theorem existsUnique_forall_isTriangulationQuantumTrace (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ,
      ∀ (D' : Type u) [TopologicalSpace D'] [ChartedSpace (EuclideanHalfSpace 2) D']
        [IsManifold (𝓡∂ 2) ∞ D'] (o'' : Manifold.Orientation (𝓡∂ 2) D')
        (τ' : IdealTriangulation D' Unit (Fin 3)), τ'.IsSmooth (𝓡∂ 2) o'' →
        IsTriangulationQuantumTrace w o'' lam τ' Tr := by
  obtain ⟨Tr, hTr, huniq⟩ := existsUnique_isTriangulationQuantumTrace (R := R) w hτ h
  exact ⟨Tr, fun D' _ _ _ o'' τ' hτ' => (isTriangulationQuantumTrace_iff_of_isSmooth hτ hτ').2 hTr,
    fun Tr' hTr' => huniq Tr' (hTr' D o' τ hτ)⟩

end Model

/-! ### Surfaces glued from triangles -/

section Glued

variable {R : Type*} [CommRing R]

/-- **Every surface glued from triangles has exactly one quantum trace.**  Glue finitely many
ideal triangles along a pattern in which every edge is one or two sides: the glued surface, with
its charts, its orientation and its own triangles as faces, has exactly one quantum trace.  The
once-punctured torus and the thrice-punctured sphere, each glued from two triangles, are such
surfaces. -/
theorem existsUnique_isTriangulationQuantumTrace_ofSide {F : Type} {E : Type*} [Fintype F]
    {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (w : Rˣ) :
    ∃! Tr : StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹ →ₐ[R]
        (↥(ChekhovFock.balanced w (IdealTriangulation.ofSide side hsurj hs.out).side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w IdealRealization.orientation
        (IdealTriangulation.ofSide side hsurj hs.out) triangle Tr :=
  existsUnique_isTriangulationQuantumTrace w triangle_isSmooth
    (IdealTriangulationSmoothSanity.ofSide_isSmooth hsurj)

/-- **The quantum trace of the ideal triangle.**  The ideal triangle with its charts, read on
itself, has exactly one quantum trace. -/
theorem existsUnique_isTriangulationQuantumTrace_triangle (w : Rˣ) :
    ∃! Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
        (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr :=
  existsUnique_isTriangulationQuantumTrace w triangle_isSmooth triangle_isSmooth

/-- **The quantum trace of the square.**  The square, two ideal triangles glued along a side,
has exactly one quantum trace. -/
theorem existsUnique_isTriangulationQuantumTrace_square (w : Rˣ) :
    ∃! Tr : StatedSkein (IdealRealization.orientation (side := GluingSanity.squareSide)) R
        w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w GluingSanity.square.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w IdealRealization.orientation GluingSanity.square triangle
        Tr :=
  existsUnique_isTriangulationQuantumTrace w triangle_isSmooth square_isSmooth

end Glued

/-! ### The ideal triangle with its charts -/

section Concrete

variable {R : Type*} [CommRing R]

/-- **A real arc around a corner with its value.**  In the thickened ideal triangle there is,
for every `k` and all states `ε₁`, `ε₂`, a stated arc `K` from the middle of the side `k + 1` to
the middle of the side `k` such that every quantum trace of the triangle sends the class of `K`
to `0` if `(ε₁, ε₂) = (-, +)` and else to the Weyl ordered monomial `[Z_{k+1} ^ ε₁ Z_k ^ ε₂]`. -/
theorem exists_cornerArc_forall_apply (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (∃ p₁ p₂, K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1) ∧
      ∀ Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
          (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ,
        IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr →
          ((Tr (StatedSkein.mk _ R w⁻¹ K)).unop : ChekhovFock R w triangle.side) =
            cornerValue w triangle.side () k ε₁ ε₂ := by
  obtain ⟨K, hK, h⟩ := exists_cornerArc_forall_trS (R := R) w k ε₁ ε₂
  exact ⟨K, hK, fun Tr hTr => h _ (isTriangulationQuantumTrace_iff.1 hTr)⟩

/-- **The value of a corner arc in the generators.**  The arc `K` around a corner of the ideal
triangle, from the middle of the side `k + 1` with state `ε₁` to the middle of the side `k` with
state `ε₂`, goes under every quantum trace of the triangle to `0` if `(ε₁, ε₂) = (-, +)` and
else to `w ^ (-ε₁ ε₂) Z_{k+1} ^ ε₁ Z_k ^ ε₂`, where `Z_i` is the generator of the side `i`: the
value is a product of powers of two generators, in which no listing of the edges enters. -/
theorem exists_cornerArc_forall_apply_eq_smul (w : Rˣ) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide),
      (∃ p₁ p₂, K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ triangle.IsSidePoint () (k + 1) (1 / 2) p₁.1 ∧
        triangle.IsSidePoint () k (1 / 2) p₂.1) ∧
      ∀ Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
          (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ,
        IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr →
          ((Tr (StatedSkein.mk _ R w⁻¹ K)).unop : ChekhovFock R w triangle.side) =
            if ε₁ = -1 ∧ ε₂ = 1 then 0
            else ((w ^ (-((ε₁ : ℤ) * (ε₂ : ℤ))) : Rˣ) : R) •
              (((ChekhovFock.gen w triangle.side (k + 1) ^ (ε₁ : ℤ) :
                  (ChekhovFock R w triangle.side)ˣ) : ChekhovFock R w triangle.side) *
                ((ChekhovFock.gen w triangle.side k ^ (ε₂ : ℤ) :
                  (ChekhovFock R w triangle.side)ˣ) : ChekhovFock R w triangle.side)) := by
  obtain ⟨K, hK, h⟩ := exists_cornerArc_forall_apply (R := R) w k ε₁ ε₂
  refine ⟨K, hK, fun Tr hTr => ?_⟩
  rw [h Tr hTr]
  split_ifs with hε
  · exact if_pos hε
  · convert cornerValue_eq_smul w triangle.side () injective_triangle_side k ε₁ ε₂ hε <;> rfl

/-- **The two orders of the heights give different values.**  In the thickened ideal triangle
there are a vertical arc `K₁` from the side `1` to the side `0` and a vertical arc `K₂` from the
side `2` to the side `1`, with all states `+`, such that every quantum trace of the triangle
sends `K₁` stacked above `K₂` to `w [Z₀ Z₁² Z₂]` and `K₂` stacked above `K₁` to
`w⁻¹ [Z₀ Z₁² Z₂]`. -/
theorem exists_apply_stack_corner (w : Rˣ) :
    ∃ (K₁ K₂ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ q₁ q₂ : IdealRealization triangleSide × ℝ),
      K₁.IsVerticalArc p₁ p₂ 1 1 ∧ p₁.1 ∈ triangle.edgeSet 1 ∧ p₂.1 ∈ triangle.edgeSet 0 ∧
        K₂.IsVerticalArc q₁ q₂ 1 1 ∧ q₁.1 ∈ triangle.edgeSet 2 ∧ q₂.1 ∈ triangle.edgeSet 1 ∧
        ∀ Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
            (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ,
          IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr →
            ((Tr (StatedSkein.mk _ R w⁻¹ (K₁.stack K₂))).unop : ChekhovFock R w triangle.side) =
                (w : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] ∧
              ((Tr (StatedSkein.mk _ R w⁻¹ (K₂.stack K₁))).unop :
                  ChekhovFock R w triangle.side) =
                ((w⁻¹ : Rˣ) : R) • ChekhovFock.monomial w triangleSide ![1, 2, 1] := by
  obtain ⟨K₁, p₁, p₂, hK₁, s₁, s₂, -⟩ := exists_isElementaryValue_corner (R := R) w 0 1 1
  obtain ⟨K₂, q₁, q₂, hK₂, s₃, s₄, -⟩ := exists_isElementaryValue_corner (R := R) w 1 1 1
  have h₁ : p₁.1 ∈ triangle.edgeSet (triangle.side () (0 + 1)) := s₁.mem_edgeSet
  have h₂ : p₂.1 ∈ triangle.edgeSet (triangle.side () 0) := s₂.mem_edgeSet
  have h₃ : q₁.1 ∈ triangle.edgeSet (triangle.side () (1 + 1)) := s₃.mem_edgeSet
  have h₄ : q₂.1 ∈ triangle.edgeSet (triangle.side () 1) := s₄.mem_edgeSet
  refine ⟨K₁, K₂, p₁, p₂, q₁, q₂, hK₁, h₁, h₂, hK₂, h₃, h₄, fun Tr hTr => ⟨?_, ?_⟩⟩
  · rw [apply_stack_corner hTr hK₁ h₁ h₂ hK₂ h₃ h₄]
    exact (cornerValue_mul_cornerValue_succ w).1
  · rw [apply_stack_corner hTr hK₂ h₃ h₄ hK₁ h₁ h₂]
    exact (cornerValue_mul_cornerValue_succ w).2

/-- **The parameter is forced.**  In the thickened ideal triangle take the arcs of the state
exchange relation at the side `0` with the outer states `-` on the side `1` and `+` on the side
`2`: `A`, `A'` from the side `1` to the side `0`, `B`, `B'` from the side `0` to the side `2`,
and `C` from the side `2` to the side `1`.  For every quantum trace of the triangle at the
Chekhov–Fock parameter `w` and every unit `r`, the values on `A` stacked above `B`, on `A'`
stacked above `B'` and on `C` satisfy the state exchange relation `T₁ = r⁴ T₂ + r⁻¹ T₃` exactly
when `r = w⁻¹`: the stated skein algebra is taken at `A^(1/2) = w⁻¹`. -/
theorem exists_apply_stateExchange_iff (w : Rˣ) :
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
      ∀ Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
          (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ,
        IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr →
          ∀ r : Rˣ,
            ((Tr (StatedSkein.mk _ R w⁻¹ (A.stack B))).unop : ChekhovFock R w triangle.side) =
                ((r ^ 4 : Rˣ) : R) •
                    ((Tr (StatedSkein.mk _ R w⁻¹ (A'.stack B'))).unop :
                      ChekhovFock R w triangle.side) +
                  ((r⁻¹ : Rˣ) : R) •
                    ((Tr (StatedSkein.mk _ R w⁻¹ C)).unop : ChekhovFock R w triangle.side) ↔
              r = w⁻¹ := by
  obtain ⟨A, A', B, B', C, hA, hA', hB, hB', hC, h⟩ := exists_trS_stateExchange_iff (R := R) w
  exact ⟨A, A', B, B', C, hA, hA', hB, hB', hC, fun Tr hTr r =>
    (h _ (isTriangulationQuantumTrace_iff.1 hTr) r).1⟩

/-- The triangle with its charts has no quantum trace for the orientation opposite to that of
its charts. -/
theorem not_isTriangulationQuantumTrace_triangle_neg (w : Rˣ)
    (TrN : StatedSkein (-IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
      (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ) :
    ¬ IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle TrN :=
  not_isTriangulationQuantumTrace_neg triangle_isSmooth TrN

end Concrete

/-! ### The square: a surface with two faces -/

section Square

open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R]

/-- **The quantum trace is local.**  In the thickened square, two triangles glued along a side,
for all states `ε₁`, `ε₂` there is a vertical arc from a point of the edge `2`, with state `ε₁`,
to a point of the edge `1`, with state `ε₂`, two sides of the square in one face, that every
quantum trace of the square sends to `[Z₂ ^ ε₁ Z₁ ^ ε₂]`, the monomial with these exponents on
the edges `2` and `1` of the five edges of the square, or to `0` for the states `(-, +)`: the
value of the quantum trace of the triangle. -/
theorem exists_squareArc_forall_apply (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide))
      (p₁ p₂ : IdealRealization squareSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ p₁.1 ∈ square.edgeSet 2 ∧ p₂.1 ∈ square.edgeSet 1 ∧
        ∀ Tr : StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹ →ₐ[R]
            (↥(ChekhovFock.balanced w square.side))ᵐᵒᵖ,
          IsTriangulationQuantumTrace w IdealRealization.orientation square triangle Tr →
            ((Tr (StatedSkein.mk _ R w⁻¹ K)).unop : ChekhovFock R w square.side) =
              if ε₁ = -1 ∧ ε₂ = 1 then 0
              else ChekhovFock.monomial w square.side ![0, (ε₂ : ℤ), (ε₁ : ℤ), 0, 0] := by
  obtain ⟨K, p₁, p₂, hK, h₁, h₂, h⟩ := exists_squareArc_forall_trS (R := R) w ε₁ ε₂
  exact ⟨K, p₁, p₂, hK, h₁, h₂, fun Tr hTr => h _ (isTriangulationQuantumTrace_iff.1 hTr)⟩

/-- **The state sum at the diagonal.**  In the thickened square, for all states `ε₁`, `ε₂` there
is a vertical arc from a point of the edge `1`, with state `ε₁`, to a point of the edge `3`,
with state `ε₂`, two sides of the square in different faces, that every quantum trace of the
square sends to `[Z₀⁻¹ Z₁ ^ ε₁ Z₃ ^ ε₂]`, plus `[Z₀ Z₁ Z₃]` when both states are `+`, where `Z₀`
is the generator of the diagonal: the sum over the two states at the point where the arc
crosses the diagonal of the products of the values of the two pieces. -/
theorem exists_crossArc_forall_apply (w : Rˣ) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide))
      (p₁ p₂ : IdealRealization squareSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ p₁.1 ∈ square.edgeSet 1 ∧ p₂.1 ∈ square.edgeSet 3 ∧
        ∀ Tr : StatedSkein (IdealRealization.orientation (side := squareSide)) R w⁻¹ →ₐ[R]
            (↥(ChekhovFock.balanced w square.side))ᵐᵒᵖ,
          IsTriangulationQuantumTrace w IdealRealization.orientation square triangle Tr →
            ((Tr (StatedSkein.mk _ R w⁻¹ K)).unop : ChekhovFock R w square.side) =
              ChekhovFock.monomial w square.side ![-1, (ε₁ : ℤ), 0, ε₂, 0] +
                if ε₁ = 1 ∧ ε₂ = 1 then ChekhovFock.monomial w square.side ![1, 1, 0, 1, 0]
                else 0 := by
  obtain ⟨K, p₁, p₂, hK, h₁, h₂, h⟩ := exists_crossArc_forall_trS (R := R) w ε₁ ε₂
  exact ⟨K, p₁, p₂, hK, h₁, h₂, fun Tr hTr => h _ (isTriangulationQuantumTrace_iff.1 hTr)⟩

end Square

/-! ### A homomorphism that is not the quantum trace -/

section Conjugation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : StatedSkein (IdealRealization.orientation (side := triangleSide)) R w⁻¹ →ₐ[R]
    (↥(ChekhovFock.balanced w triangle.side))ᵐᵒᵖ}

/-- **Something that is not the quantum trace.**  Let `w ^ 4 ≠ 1`.  A quantum trace of the ideal
triangle followed by the conjugation by the square of the generator of a side, which is an
automorphism of the balanced Chekhov–Fock algebra, is a homomorphism of algebras that is not the
quantum trace: it gives the arc around the corner between the sides `k + 1` and `k` with states
`+`, `+` the value `w⁻⁴ [Z_{k+1} Z_k]` in place of `[Z_{k+1} Z_k]`. -/
theorem not_isTriangulationQuantumTrace_conj_comp (hw : (w : R) ^ 4 ≠ 1) (k : Fin 3)
    (hTr : IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle Tr) :
    ¬ IsTriangulationQuantumTrace w IdealRealization.orientation triangle triangle
      (AlgHom.opComm.symm
        ((MulSemiringAction.toAlgEquiv R ↥(ChekhovFock.balanced w triangle.side)
          (ConjAct.toConjAct (sideSquare w triangle.side k))).toAlgHom.comp
            (AlgHom.opComm Tr))) := fun h =>
  not_isStatedQuantumTrace_conj_comp hw k (isTriangulationQuantumTrace_iff.1 hTr)
    (isTriangulationQuantumTrace_opComm_symm_iff.1 h)

end Conjugation

end Skein.TriangulationTraceSanity
