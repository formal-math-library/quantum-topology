import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Formula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BandSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.KirbyInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SplitUnion

/-!
# The state sum as a product of two link values

If the chain mail of a triangulation is Kirby equivalent to the split union of two framed links
and of `v + t - 2` unknots framed zero, where `v` and `t` count the vertices and the tetrahedra,
then the state sum is the product of the numbers that the formula gives to the two links.

## Main results

* `Canon.Modular.linkValue_flatUnknots`
* `Canon.ChainMail.stateSum_eq_linkValue_mul_linkValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- Each of a series of split unknots framed zero multiplies the number of a link by `D`. -/
theorem Modular.linkValue_flatUnknots {D : k} (hD : D ^ 2 = sphericalDim k C)
    (Q : ℕ → SpatialFramedLink) {n : ℕ}
    (h : ∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) :
    linkValue k C D (Q n) = D ^ n * linkValue k C D (Q 0) := by
  have hD0 : D ≠ 0 := fun h0 =>
    sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
      (by rw [← hD, h0, zero_pow two_ne_zero])
  have hp := gaussSumInv_ne_zero (IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linkValue_splitUnion_flatUnknot D hD hD0 hp (h n n.lt_succ_self),
      ih fun i hi => h i (hi.trans n.lt_succ_self), pow_succ]
    ring

namespace ChainMail

open SlicedTangle StateSum

open Classical in
/-- If the link of the chain mail of `T` is Kirby equivalent to the split union of `A`, `B` and
`v + t - 2` unknots framed zero, then the state sum of `T` is the product of the numbers of `A` and
of `B`. -/
theorem stateSum_eq_linkValue_mul_linkValue {V : Type*} [DecidableEq V] [Fintype V]
    (T : OrientedSingularManifold V)
    (hedges : Fintype.card (T.Simplex 1) =
      Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3))
    (htriangles : Fintype.card (T.Simplex 2) = 2 * Fintype.card (T.Simplex 3))
    {D : k} (hD : D ^ 2 = sphericalDim k C)
    {m : ℕ} (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) {L A B : SpatialFramedLink}
    (hL : (word T (e ∘ Sum.inl) (e ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L)
    (Q : ℕ → SpatialFramedLink) {n : ℕ}
    (hn : n + 2 = Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3))
    (h0 : A.IsSplitUnion B (Q 0))
    (hQ : ∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1)))
    (hLQ : L.IsKirbyEquivalent (Q n)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    stateSum k T (fun s : SimpleClass C => s.rep) (isCompleteSimpleFamily_rep k) =
      Modular.linkValue k C D A * Modular.linkValue k C D B := by
  have hS : sphericalDim k C ≠ 0 := sphericalDim_ne_zero_of_isModularCategory
  have hD0 : D ≠ 0 := fun h => hS (by rw [← hD, h, zero_pow two_ne_zero])
  have hp := gaussSumInv_ne_zero (IsModularCategory.isUnit_sMatrix (k := k) (C := C))
  have hd := isComponentLabelled_word T e
  have hb : Function.Bijective (Sum.elim (e ∘ Sum.inl) (e ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr]
    exact e.bijective
  have h := Modular.linkValue_eq_of_isKirbyEquivalent_of_slide hD
    (fun _ _ => Modular.linkValue_eq_of_isBandSlide D) hLQ
  rw [Modular.linkValue_eq D hd hL, reshetikhinTuraevFormula_word T _ _ hD hb hd hL,
    Modular.linkValue_flatUnknots hD Q hQ, Modular.linkValue_splitUnion D hp h0,
    hedges, htriangles,
    show (2 * Fintype.card (T.Simplex 0) + (2 * Fintype.card (T.Simplex 3) : ℕ) : ℤ) -
      (Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3) : ℕ) - 1 = ((n + 1 : ℕ) : ℤ) by
        push_cast; omega,
    zpow_natCast, pow_succ D n] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hD0) hD0) (h.trans ?_)
  ring

end ChainMail

end Canon
