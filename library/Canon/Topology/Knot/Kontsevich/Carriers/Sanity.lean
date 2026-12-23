import Canon.Topology.Knot.Kontsevich.Carriers
import Canon.Models.KontsevichCarriers.SliceExists
import Canon.Models.KontsevichCarriers.Pairing

noncomputable section

namespace KontsevichCarriersSanity

open KontsevichCarriers

section Slice

variable {X₀ X : TangleSkeleton} {K : Tangle X₀} {a b : ℝ} {S : SliceTangle X}

/-- A slice of `K` between the levels `a` and `b` is lowered by `a`: its oriented image is the
part of `K` between the levels, shifted down by `a`. -/
theorem isSliceOf_orientedImage (h : SliceTangle.IsSliceOf K a b S) :
    S.orientedImage = (fun q => (q.1 - !₂[0, 0, a], q.2)) ''
      {q ∈ K.orientedImage | q.1 2 ∈ Set.Icc a b} :=
  h.2.2

/-- A slice of `K` between the levels `a` and `b` has height `b - a`. -/
theorem isSliceOf_height (h : SliceTangle.IsSliceOf K a b S) : S.height = b - a :=
  h.2.1

end Slice

section Super

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- Degenerate case: the zero operator is the superadjoint action of every element of the zero
bracket. -/
theorem isSuperAdjoint_zeroBracket (p : ZMod 2) (x : L) :
    IsSuperAdjoint (zeroBracket 𝓛) p x 0 := by
  refine ⟨rfl, fun q y _ s => ?_⟩
  simp [zeroBracket]

/-- The Koszul sign bites: an odd superadjoint operator passes an odd generator with the sign
`-1`. -/
theorem isSuperAdjoint_odd_odd {g : LieSuperalgebra 𝓛} {x y : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g 1 x D) (hy : y ∈ 𝓛 1) (s : SuperSymmetricAlgebra 𝓛) :
    D (superSymι 𝓛 y * s) = superSymι 𝓛 (g.bracket x y) * s - superSymι 𝓛 y * D s := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [hD.2 1 y hy s, h1, one_mul, pow_one, sub_eq_add_neg]
  congr 1

/-- A contraction by `B(x, ·)` sends a generator `y` to the scalar `B(x, y)`, in this slot
order. -/
theorem isContraction_ι {B : LinearMap.BilinForm k L} {p q : ZMod 2} {x y : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛}
    (hD : IsContraction B p x D) (hy : y ∈ 𝓛 q) : D (superSymι 𝓛 y) = B x y • 1 := by
  have h := hD.2 q y hy 1
  simp only [mul_one, hD.1, mul_zero, smul_zero, add_zero] at h
  exact h

end Super

end KontsevichCarriersSanity

namespace KontsevichCarriersSanity

open KontsevichCarriers KontsevichCarriers.SuperSymmetricAlgebra

section BuiltSlice

variable {X₀ : TangleSkeleton} (K : Tangle X₀) {a b : ℝ}

/-- The slice of `K` between admissible levels is the part of `K` between them. -/
theorem sliceOf_isSliceOf (h : SliceLevelsAdmissible K a b) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ K.height) : SliceTangle.IsSliceOf K a b (SliceCutting.sliceOf K h ha hab hb) :=
  SliceCutting.sliceOf_isSliceOf K h ha hab hb (SliceCutting.slice_cover K h ha hab hb)

/-- Ours, not printed in the source: admissible levels cut a slice tangle. -/
theorem sliceExists : sliceExistsStatement :=
  sliceExistsStatement_holds

/-- Separation: a slice tangle of the wrong height is no slice of `K`. -/
theorem not_isSliceOf_of_height {X : TangleSkeleton} {S : SliceTangle X}
    (hS : S.height ≠ b - a) : ¬ SliceTangle.IsSliceOf K a b S :=
  fun h => hS (isSliceOf_height h)

end BuiltSlice

section BuiltSuper

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- The built superadjoint operator of an odd `x` passes an odd generator with the sign `-1`. -/
theorem superAdjoint_odd_odd (g : LieSuperalgebra 𝓛) {x y : L} (hx : x ∈ 𝓛 1) (hy : y ∈ 𝓛 1)
    (s : SuperSymmetricAlgebra 𝓛) :
    superAdjoint g hx (superSymι 𝓛 y * s) =
      superSymι 𝓛 (g.bracket x y) * s - superSymι 𝓛 y * superAdjoint g hx s :=
  isSuperAdjoint_odd_odd (isSuperAdjoint_superAdjoint g hx) hy s

/-- Ours, not printed in the source: each homogeneous element acts by exactly one
superderivation extending its bracket. -/
theorem superAdjoint_existsUnique (g : LieSuperalgebra 𝓛) : superAdjointStatement g :=
  superAdjointStatement_holds g

/-- The built contraction by `B(x, ·)` sends a generator `y` to `B(x, y)`. -/
theorem contraction_ι {B : LinearMap.BilinForm k L} (hB : IsEvenForm 𝓛 B) {p q : ZMod 2}
    {x y : L} (hx : x ∈ 𝓛 p) (hy : y ∈ 𝓛 q) :
    contraction hB hx (superSymι 𝓛 y) = B x y • 1 :=
  isContraction_ι (isContraction_contraction hB hx) hy

/-- The metric pairing exists for an even invariant form, generator acting from the right. -/
theorem pairing_exists (g : LieSuperalgebra 𝓛) (B : LinearMap.BilinForm k L) :
    superPairingRightStatement g B :=
  superPairingRightStatement_holds g B

end BuiltSuper

end KontsevichCarriersSanity

#print axioms KontsevichCarriersSanity.sliceExists
#print axioms KontsevichCarriersSanity.superAdjoint_existsUnique
#print axioms KontsevichCarriersSanity.pairing_exists
#print axioms KontsevichCarriersSanity.superAdjoint_odd_odd
#print axioms KontsevichCarriersSanity.contraction_ι
#print axioms KontsevichCarriersSanity.sliceOf_isSliceOf
