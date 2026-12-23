/-
The Reshetikhin–Turaev invariant of a cyclic pointed category is a Gauss sum.
-/
import Canon.Bridge.Proofs.GaussSum.PresentedPairing
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Lemmas.Inertia.Presentation
import Canon.Lemmas.ReshetikhinTuraev.InvariantTransfer
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.QuantumInvariant.MOO.Proofs.PointedValue

/-!
# The Reshetikhin–Turaev invariant of cyclic pointed categories

In a cyclic pointed category of `ζ = root N` the Reshetikhin–Turaev invariant of the result of
surgery on a framed link is the normalised Gauss sum of the linking matrix, up to powers of `√N`.

## Main results

* `MurakamiOhtsukiOkada.mul_braidClosureValue_eq`: the value of a braid word.
* `MurakamiOhtsukiOkada.isInvariant_iff_mul_eq`: the invariant of the result of a surgery.
-/

universe v u

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

/-- An identity between powers of two numbers and of a square root of their product. -/
private theorem pow_mul_mul_zpow_eq_div {K : Type*} [Field K] {a b D : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hD : D ≠ 0) (h : a * b = D * D) {m p q : ℕ} (hm : p + q ≤ m) (G : K) :
    D ^ (m - p - q) * (D * (b ^ ((p : ℤ) - q) * D ^ (-((p : ℤ) - q) - m - 1) * G)) =
      G / (a ^ p * b ^ q) := by
  obtain ⟨ν, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h' : (a * b) ^ p = D ^ (2 * p) := by rw [h, pow_mul, sq]
  rw [show p + q + ν - p - q = ν by omega, zpow_sub₀ hb, zpow_natCast, zpow_natCast,
    show -((p : ℤ) - q) - (p + q + ν : ℕ) - 1 = -((2 * p + ν + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_succ, pow_add, ← h', mul_pow]
  field_simp

namespace MurakamiOhtsukiOkada

variable {N : ℕ} [NeZero N] {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Limits.HasFiniteBiproducts C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ZMod N → C} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The value of a braid word in a cyclic pointed category is the normalised Gauss sum of the
linking matrix of its framed closure, up to powers of `√N`. -/
theorem mul_braidClosureValue_eq (hP : TensorCat.IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2))
    [Fintype (TensorCat.SimpleClass C)] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : Braid.IsFramedClosure w L e) :
    let A := L.toLink.linkingMatrix L.framing
    let D : ℂ := (Real.sqrt N : ℂ)
    D ^ (m - (A.map (Int.cast : ℤ → ℝ)).posInertia - (A.map (Int.cast : ℤ → ℝ)).negInertia) *
      (D * ReshetikhinTuraev.braidClosureValue ℂ θ D w) = normalisedGaussSum N (root N) A := by
  intro A D
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast NeZero.pos N))
  have hF := (isColourSum_iff_eq_gaussSum hP hd hs hu hadd htw root_pow_two_mul root_pow_mul_self
    L _).1 ⟨hP.2, n, w, e, h, rfl⟩
  have hΔ : ReshetikhinTuraev.braidClosureValue.gaussSumInv ℂ θ V =
      gaussSum N (root N) (-1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    rw [← sum_twistScalar_inv_eq_gaussSum (root N) _ htw]
    exact Finset.sum_congr rfl fun y _ => by rw [hd _ (hs y), one_pow, mul_one]
  have hm : Fintype.card (ReshetikhinTuraev.Component w) = m :=
    (Fintype.card_of_bijective h.bijective).symm.trans (Fintype.card_fin m)
  rw [ReshetikhinTuraev.braidClosureValue, ← ReshetikhinTuraev.ofFamily_congr θ
    (Equiv.ofBijective _ (TensorCat.bijective_mk_cyclic hs hu)) V _ (fun x =>
      have := hs x
      (TensorCat.SimpleClass.nonempty_out_mk_iso (V x)).some.symm) D w,
    ReshetikhinTuraev.braidClosureValue.ofFamily, hF, hΔ,
    ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature, h.posInertia_linkingMatrix,
    h.negInertia_linkingMatrix, hm, normalisedGaussSum]
  refine pow_mul_mul_zpow_eq_div gaussSum_root_one_ne_zero gaussSum_root_neg_one_ne_zero hD ?_
    ((Matrix.posInertia_add_negInertia_le _).trans_eq (Fintype.card_fin m)) _
  rw [gaussSum_root_one_mul_neg_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast]

/-- **The Reshetikhin–Turaev invariant of a cyclic pointed category** at the result of surgery on
a framed link is the normalised Gauss sum of the linking matrix, up to powers of `√N`. -/
theorem isInvariant_iff_mul_eq (hP : TensorCat.IsPremodular ℂ θ)
    (hd : ∀ S : C, Simple S → TensorCat.ribbonScalarDim ℂ θ S = 1) (hs : ∀ x, Simple (V x))
    (hu : ∀ S : C, Simple S → ∃! x, Nonempty (S ≅ V x))
    (hadd : ∀ x y, Nonempty (V x ⊗ V y ≅ V (x + y)))
    (htw : ∀ x, TensorCat.twistScalar ℂ θ (V x) = root N ^ (x.val ^ 2))
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (h : Kirby.IsSurgery L M o) (z : ℂ) :
    let A := L.toLink.linkingMatrix L.framing
    let D : ℂ := (Real.sqrt N : ℂ)
    ReshetikhinTuraev.IsInvariant ℂ θ D M o z ↔
      D ^ (m - (A.map (Int.cast : ℤ → ℝ)).posInertia - (A.map (Int.cast : ℤ → ℝ)).negInertia) *
        (D * z) = normalisedGaussSum N (root N) A := by
  intro A D
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (by exact_mod_cast NeZero.pos N))
  have := h.connectedSpace
  constructor
  · intro hz
    obtain ⟨n, w, ⟨m', L', e, hw, h'⟩, _, _, rfl⟩ := hz.isSurgeryValue
    have hv := mul_braidClosureValue_eq hP hd hs hu hadd htw hw
    obtain ⟨φ, l, hφ, hker, hl, -, -, hval⟩ := h.exists_linkingPresentation
    obtain ⟨φ', hφ', hker', hval'⟩ := h'.exists_presentation_forall_linkingPairing
    have hr := (L.toLink.linkingMatrix_isSymm L.framing).inertia_add_finrank_of_presentation hφ hker
    have hr' := (L'.toLink.linkingMatrix_isSymm L'.framing).inertia_add_finrank_of_presentation hφ'
      hker'
    rw [Fintype.card_fin] at hr hr'
    have hν : m - (A.map (Int.cast : ℤ → ℝ)).posInertia - (A.map (Int.cast : ℤ → ℝ)).negInertia =
        m' - ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia -
          ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia := by
      simp only [A]
      omega
    rw [normalisedGaussSum_eq_of_presentedPairing root_pow_two_mul root_pow_mul_self
      gaussSum_root_one_ne_zero gaussSum_root_neg_one_ne_zero
      (L.toLink.linkingMatrix_isSymm L.framing) (L'.toLink.linkingMatrix_isSymm L'.framing) hφ hker
      hφ' hker' hval (hval' l hl) (AddEquiv.refl _) fun a b a' b' ha hb => by
        rw [← Subtype.ext ha, ← Subtype.ext hb], ← hv, hν]
  · intro hz
    have hmod := TensorCat.isModular_of_cyclic hP hd hs hu hadd htw root_pow_two_mul
      root_pow_mul_self orderOf_root_sq
    have := hP.1
    have hS : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X =>
      (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2
    obtain ⟨_, -⟩ := hmod.2
    let F := Fintype.ofFinite (TensorCat.SimpleClass C)
    obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
    have hv := mul_braidClosureValue_eq hP hd hs hu hadd htw hw
    obtain rfl : z = ReshetikhinTuraev.braidClosureValue ℂ θ D w :=
      mul_left_cancel₀ hD (mul_left_cancel₀ (pow_ne_zero _ hD) (hz.trans hv.symm))
    refine .of_isSurgeryValue hmod hS ?_ ⟨n, w, ⟨m, L, e, hw, h⟩, F, inferInstance, rfl⟩
    rw [TensorCat.premodularDim_of_cyclic hP hd hs hu, sq, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

end MurakamiOhtsukiOkada
