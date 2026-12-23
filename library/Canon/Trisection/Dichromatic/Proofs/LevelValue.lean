/-
The bracket of a diagram from the value of the node over its level.
-/
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepDimensions
import Canon.Lemmas.HandleCalculus.Triplets.DoubleMorphisms
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Factors
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Premodular
import Canon.Trisection.Proofs.Algebra.RepSetting

/-!
# From the value of a level to the value of a node

The number of 1-handles read on a surgery link depends on the surgered manifold only. So, if loops
in the level of a node have the same values as the circles of the node, the value of a presentation
of the level with these loops is the value of the node times the two factors. For the restriction
along `φ : D(H) → K` the factors are `dim K` and `(dim H) ^ 2 * m`, and the bracket of a diagram is
`(dim H) ^ (g + k₀) * (dim K) ^ (g - k₀) * m ^ k₀` times the value of the node.

## Main results

* `HandleCalculus.oneHandleCount_eq_of_isPairPresentation`
* `HandleCalculus.pairValue_eq_mul_of_hasNodeValue`
* `HandleCalculus.exists_dualClasses_restrictWeight`: the weight agrees on dual classes.
* `HandleCalculus.eq_mul_of_levelValue`: the bracket, for the restriction along `φ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold gaussSum gaussSumInv)

namespace HandleCalculus

/-- The number of 1-handles of two surgery links glued onto one manifold is the same, whatever
loops lie beside them. -/
theorem oneHandleCount_eq_of_isPairPresentation {Y : ClosedOrientedManifold 3} {m m' : ℕ}
    {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {T' : Fin m' → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K F' K' : SpatialFramedLink}
    {e : Fin m ≃ Fin K.numComponents} {e' : Fin m' ≃ Fin K'.numComponents}
    (h : IsPairPresentation Y T F K e) (h' : IsPairPresentation Y T' F' K' e') :
    oneHandleCount F = oneHandleCount F' := by
  have key : ∀ {m : ℕ} {T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
      {F K : SpatialFramedLink} {e : Fin m ≃ Fin K.numComponents},
      IsPairPresentation Y T F K e →
        IsPairPresentation Y (Fin.elim0 : Fin 0 → ℝ → TangentBundle (𝓡 3) Y.carrier) F
          Canon.SurgeryExamples.emptyLink (Equiv.refl _) := by
    rintro m T F K e ⟨-, τ, ψ, σ, hτ, g, -⟩
    refine ⟨?_, τ, ψ, σ, hτ, g, fun i => i.elim0⟩
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0
  obtain ⟨n, hn, hn'⟩ := nullity_eq_of_isPairPresentation (key h) (key h')
  simp only [oneHandleCount, hn, hn', Nat.add_sub_cancel_left]

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [Fintype (SimpleClass C)] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]
  [Canon.IsFusionCategory k C]

/-- If loops in the level of a regular node pass their values to the circles of the node, the
value of a presentation of the level with these loops is the value of the node times its
factors. -/
theorem pairValue_eq_mul_of_hasNodeValue (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0)
    {u : SimpleClass C → k} {c r : k} (hc : c ≠ 0) (hr : r ≠ 0) {N : Cerf.Node M}
    (hN : N.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → M} {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
    (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) {m : ℕ}
    {L : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
    {e : Fin m ≃ Fin K.numComponents} (hP : IsPairPresentation Y L F K e)
    (hTL : ∀ z, HasPairValue Y L (fun _ => u) z → HasPairValue Y T (fun _ => u) z) {z : k}
    (hz : HasNodeValue u c r N o z) :
    pairValue k F K (fun _ => u) =
      c ^ ((N.count : ℤ) - oneHandleCount F) * r ^ oneHandleCount F * z := by
  obtain ⟨F', K', e', hP', hval⟩ := hTL _ ⟨F, K, e, hP, rfl⟩
  have hz₀ : HasNodeValue u c r N o (pairValue k F K (fun _ => u) /
      (c ^ ((N.count : ℤ) - oneHandleCount F) * r ^ oneHandleCount F)) :=
    ⟨Y, j, T, F', K', e', hj, hT, hP', by
      rw [hval, oneHandleCount_eq_of_isPairPresentation hP hP']⟩
  rw [← hz₀.eq hp hq hN hz, mul_div_cancel₀]
  exact mul_ne_zero (zpow_ne_zero _ hc) (pow_ne_zero _ hr)

section Restrict

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

/-- The weight of the colour `FΩ_C` on the classes of representations of the double, for the
restriction along `φ`. -/
def restrictWeight (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) (hK : Hopf.IsPivotalElem ℂ (1 : K))
    (a : SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))) : ℂ :=
  letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  Dichromatic.imageKirbyColour ℂ (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))
    (TensorCat.otherSimpleClassEquiv a)

/-- Taking duals permutes the classes of representations of the double and keeps their dimensions
and the weight of `FΩ_C`, so loops in this weight may run either way. -/
theorem exists_dualClasses_restrictWeight (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∃ t : SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) ≃
        SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)),
      (∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))) ∧
      (∀ s, Canon.qdim ℂ (t s).rep = Canon.qdim ℂ s.rep) ∧
      ∀ s, restrictWeight φ hK (t s) = restrictWeight φ hK s := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have : TensorCat.IsSphericalFusion ℂ (Hopf.FDRep ℂ K) := isSphericalFusion_fdRep hK
  have hD := isPremodular_ribbonTwist (k := ℂ) hv
  have := hD.1
  have : Finite (TensorCat.SimpleClass (Hopf.FDRep ℂ K)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ (Hopf.FDRep ℂ K)
  let := Fintype.ofFinite (TensorCat.SimpleClass (Hopf.FDRep ℂ K))
  have : Finite (TensorCat.SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H))) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ _
  let := Fintype.ofFinite (TensorCat.SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))
  obtain ⟨t, ht, hd, hu⟩ := exists_dualClasses
    (F := Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K)) hD
  refine ⟨t, ht, fun s => ?_, hu⟩
  rw [TensorCat.qdim_eq_ribbonScalarDim ℂ hD.2, TensorCat.qdim_eq_ribbonScalarDim ℂ hD.2]
  exact hd s

/-- A number which is `(dim H) ^ (g - j)` times the value of a level with loops, these loops
passing their values to the circles of a node with `g` tubes, is
`(dim H) ^ (g + j) * (dim K) ^ (g - j) * m ^ j` times the value of the node, for `j` 1-handles and
`m` the trace form at the image of the integral of the double. -/
theorem eq_mul_of_levelValue (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K)
    (hv : Hopf.IsRibbonElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)
      (Hopf.drinfeldElement ℂ (Hopf.DrinfeldDouble.rMatrix ℂ H)))
    (hK : Hopf.IsPivotalElem ℂ (1 : K)) {eH : H} (hl : Hopf.IsLeftIntegral ℂ eH)
    (hε : Coalgebra.counit (R := ℂ) eH = 1)
    [Fintype (SimpleClass (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)))] :
    haveI := isSemisimpleRing_double (k := ℂ) (H := H)
    letI := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    letI : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
    letI : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
      (Hopf.FDRep.ribbonCategory hv).1.1
    letI : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
    letI := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
      (Hopf.FDRep.ribbonCategory hv).2
    haveI := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    haveI := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
    ∀ {N : Cerf.Node M}, N.IsRegular → ∀ {g j : ℕ}, N.count = g → j ≤ g →
      ∀ {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {i : Y.carrier → M}
        {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}, IsLevelCopy N o Y i →
        (∀ a t, tangentMap (𝓡 3) (𝓡 4) i (T a t) = nodeBand N a t) →
        ∀ {L : Fin g → ℝ → TangentBundle (𝓡 3) Y.carrier} {F G : SpatialFramedLink}
          {p : Fin g ≃ Fin G.numComponents}, IsPairPresentation Y L F G p →
          oneHandleCount F = j →
          (∀ z, HasPairValue Y L (fun _ => restrictWeight φ hK) z →
            HasPairValue Y T (fun _ => restrictWeight φ hK) z) →
          ∀ {b z : ℂ}, b = (Module.finrank ℂ H : ℂ) ^ (g - j) *
              pairValue ℂ F G (fun _ => restrictWeight φ hK) →
            HasNodeValue (restrictWeight φ hK) (Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ K))
              (TensorCat.premodularDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2 *
                Dichromatic.transparentDim ℂ (Hopf.FDRep.ribbonCategory hv).1.2
                  (Hopf.FDRep.restrict (φ : Hopf.DrinfeldDouble ℂ H →ₐ[ℂ] K))) N o z →
            b = (Module.finrank ℂ H : ℂ) ^ (g + j) * (Module.finrank ℂ K : ℂ) ^ (g - j) *
              LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
                φ (Hopf.DrinfeldDouble.dualInclusion ℂ H
                    (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
                  Hopf.DrinfeldDouble.inrBialgHom ℂ H eH))) ^ j * z := by
  have := isSemisimpleRing_double (k := ℂ) (H := H)
  let := abelianFDRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  let : RigidCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) := Hopf.FDRep.rigidCategory
  let : BraidedCategory (Hopf.FDRep ℂ (Hopf.DrinfeldDouble ℂ H)) :=
    (Hopf.FDRep.ribbonCategory hv).1.1
  let : PivotalCategoryB (Hopf.FDRep ℂ K) := Hopf.FDRep.pivotalCategory hK
  let := TensorCat.toOtherRibbonCategory (Hopf.FDRep.ribbonCategory hv).1.2
    (Hopf.FDRep.ribbonCategory hv).2
  have := hasScalarEnd_fdRep_tensorUnit (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  have := hasScalarEnd_fdRep_simple (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  intro N hN g j hg hj o Y i T hi hT L F G p hP hF hTL b z hb hz
  have := isFusionCategory_fdRep (k := ℂ) (A := Hopf.DrinfeldDouble ℂ H)
  obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent
    (isPremodular_ribbonTwist (k := ℂ) hv) fun Y _ hY => twist_eq_id_of_mugerCenter_double hv hY
  obtain ⟨hlD, -, hεD, -⟩ := double_integral (k := ℂ) hl hε
  have ht := transparentDim_restrict φ hv hK hlD hεD
  rw [map_smul] at ht
  have hc : Dichromatic.kirbyDim ℂ (Hopf.FDRep ℂ K) = (Module.finrank ℂ K : ℂ) :=
    kirbyDim_fdRep_eq_finrank hK
  have hr := premodularDim_double_eq (k := ℂ) hv
  obtain ⟨m, hm, hmc⟩ := exists_pos_natCast_eq_mulTrace_map φ hl hε
  rw [hc, hr, ht, hmc] at hz
  rw [hb, pairValue_eq_mul_of_hasNodeValue hp hq (finrank_ne_zero ℂ K)
    (mul_ne_zero (pow_ne_zero 2 (finrank_ne_zero ℂ H)) (Nat.cast_ne_zero.2 hm.ne'))
    hN hi hT hP hTL hz, hF, hg, hmc, ← Nat.cast_sub hj, zpow_natCast]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  ring

end Restrict

end HandleCalculus

end
