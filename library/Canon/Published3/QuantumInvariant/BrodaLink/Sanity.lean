/-
Values and properties of Broda's normalised value of a framed link.
-/
import Canon.Published3.QuantumInvariant.BrodaLink
import Canon.Published3.Knot.LinkingNullity.Sanity
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.QuantumInvariant.Broda.Sanity
import Canon.ReshetikhinTuraev.ColourSum.Sanity

/-!
# Broda's normalised value of a framed link: values and properties

The invariant `Broda.IsInvariant` of a 4-manifold is the value of the framed links that present
it.  The empty link has the value one, and so has the unknot with the framing zero; the unknot
with the framing one has the value `a₊ / x`.  In the semion category every framed knot has exactly
one value, which depends on the framing modulo four.  A category that is not 4-conformed, and a
scalar whose square is not `b`, give no value.
-/

namespace Published3.Broda.BrodaLinkSanity

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {x z : k} {m n : ℕ}

/-- Property. The value of a braid word is a value of the framed link that is its closure. -/
theorem isLinkValue_value [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]
    (hC : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ) {w : List (Fin (n - 1) × Bool)}
    {L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (h : Braid.IsFramedClosure w L e) :
    IsLinkValue k θ x L
      (_root_.Broda.IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w) := by
  refine ⟨hC, hx, inferInstance, inferInstance, _, ⟨hC.1.2, n, w, e, h, rfl⟩, ?_⟩
  rw [_root_.Broda.IsInvariant.value, ← Knot.LinkingNullitySanity.linkingNullity_eq_nullity h,
    ← Fintype.card_congr (Equiv.ofBijective e h.bijective), Fintype.card_fin]

/-- Every value of a framed link is the value of a braid word whose closure is the link. -/
theorem exists_eq_value
    {L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsLinkValue k θ x L z) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
      Braid.IsFramedClosure w L e ∧ ∃ (_ : Fintype (SimpleClass C))
        (_ : HasBiproduct fun a : SimpleClass C => a.out),
        z = _root_.Broda.IsInvariant.value k θ (fun a : SimpleClass C => a.out) x w := by
  obtain ⟨-, -, i₁, i₂, s, ⟨-, n, w, e, h, rfl⟩, rfl⟩ := h
  refine ⟨n, w, e, h, i₁, i₂, ?_⟩
  rw [_root_.Broda.IsInvariant.value, ← Knot.LinkingNullitySanity.linkingNullity_eq_nullity h,
    ← Fintype.card_congr (Equiv.ofBijective e h.bijective), Fintype.card_fin]

/-- Link. The generalized Broda invariants of an oriented 4-manifold are the values of the framed
links that present it, for a category whose simple objects have only scalar endomorphisms. -/
theorem isInvariant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    _root_.Broda.IsInvariant k θ x W o z ↔
      ∃ (m : ℕ) (L : _root_.Knot.IntFramedLink (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (d : Set (Fin m)),
        Kirby.IsDottedPresentation L d W o ∧ IsLinkValue k θ x L z := by
  constructor
  · rintro ⟨hC, hx, -, n, w, m, L, e, d, h, hL, i₁, i₂, rfl⟩
    exact ⟨m, L, d, hL, isLinkValue_value hC hx h⟩
  · rintro ⟨m, L, d, hL, hz⟩
    obtain ⟨n, w, e, h, i₁, i₂, rfl⟩ := exists_eq_value hz
    exact ⟨hz.1, hz.2.1, hS, n, w, m, L, e, d, h, hL, i₁, i₂, rfl⟩

/-- Value. The empty link has exactly the value one. -/
theorem isLinkValue_empty_iff (hC : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsLinkValue k θ x L z ↔ z = 1 := by
  have hF := hC.1.1
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hF.unit_end
  have hν : Knot.linkingNullity L = 0 := Nat.zero_sub _
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  constructor
  · rintro ⟨-, -, i₁, i₂, s, hs, rfl⟩
    rw [(isColourSum_empty_iff hC.1.2 h1 L s).1 hs, hν]
    simp
  · rintro rfl
    refine ⟨hC, hx, this, inferInstance, 1, (isColourSum_empty_iff hC.1.2 h1 L 1).2 rfl, ?_⟩
    rw [hν]
    simp

/-- Value. The unknot with the framing zero has the value one. -/
theorem isLinkValue_unknot_zero (hC : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ) :
    IsLinkValue k θ x (⟨_root_.Knot.unknot.toSphere, fun _ => 0⟩ :
      _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) 1 := by
  have hF := hC.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := isLinkValue_value hC hx Braid.isFramedClosure_nil_unknot
  rwa [_root_.Broda.value_nil_one k θ x hC.1 hC.2.2] at h

/-- Value. The unknot with the framing one has the value `a₊ / x`, and the unknot with the framing
minus one has the value `a₋ / x`. -/
theorem isLinkValue_unknot_one (hC : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) (b : Bool) :
    IsLinkValue k θ x (⟨_root_.Knot.unknot.toSphere, fun _ => if b then 1 else -1⟩ :
      _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (gaussSum k θ (if b then 1 else -1) / x) := by
  have hF := hC.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := isLinkValue_value hC hx (Braid.isFramedClosure_singleton_unknot b)
  rw [div_eq_mul_inv]
  cases b
  · rwa [_root_.Broda.value_neg_kink k θ x hC.1 hS] at h
  · rwa [_root_.Broda.value_pos_kink k θ x hC.1 hS] at h

/-- Value. The Hopf link with both framings zero has the value one. -/
theorem isLinkValue_hopf (hC : IsFourConformed k θ) (hx : x ^ 2 = hopfValue k θ) :
    IsLinkValue k θ x
      (⟨(Braid.ClosedBraid.closedBraid _ id Braid.existsUnique_sameCycle_sq).toSphere,
        fun _ => 0⟩ :
      _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) 1 := by
  have hF := hC.1.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := isLinkValue_value hC hx (Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq)
  rwa [_root_.Broda.value_hopf k θ x hC.1, hx, mul_inv_cancel₀ hC.2.1] at h

/-- Property. A category that is not 4-conformed gives no value, and neither does a scalar whose
square is not the value of the Hopf link. -/
theorem not_isLinkValue (h : ¬ IsFourConformed k θ ∨ x ^ 2 ≠ hopfValue k θ)
    (L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsLinkValue k θ x L z :=
  fun hz => h.elim (fun h => h hz.1) fun h => h hz.2.1

/-- Value. In the semion category over the complex numbers, where `b = N = 2`, a framed knot has
exactly one value for a square root `x` of two: it is one when the framing `a` is zero, and
`(1 + i ^ a) / x` otherwise. -/
theorem isLinkValue_semion_knot_iff {x z : ℂ} (hx : x ^ 2 = 2)
    (L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsLinkValue ℂ (VecG.twist VecG.semion) x L z ↔
      z = if L.framing 0 = 0 then 1 else (1 + Complex.I ^ L.framing 0) / x := by
  have hb : hopfValue ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.hopfValue_twist, Fintype.sum_eq_add (1 : Multiplicative (ZMod 2)) VecG.genTwo
      VecG.one_ne_genTwo (fun g hg => absurd (VecG.eq_one_or_eq_genTwo g) (by simpa using hg)),
      Fintype.sum_eq_add (1 : Multiplicative (ZMod 2)) VecG.genTwo VecG.one_ne_genTwo
        (fun g hg => absurd (VecG.eq_one_or_eq_genTwo g) (by simpa using hg)),
      Fintype.sum_eq_add (1 : Multiplicative (ZMod 2)) VecG.genTwo VecG.one_ne_genTwo
        (fun g hg => absurd (VecG.eq_one_or_eq_genTwo g) (by simpa using hg))]
    simp [VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit]
    norm_num
  have hN : premodularDim ℂ (VecG.twist VecG.semion) = 2 := by
    rw [VecG.premodularDim_twist]
    simp
  have hC : IsFourConformed ℂ (VecG.twist VecG.semion) :=
    ⟨VecG.isPremodular_twist _, by simp [hb], by simp [hN]⟩
  have key (i₁ : Fintype (SimpleClass (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle
        VecG.semion))))
      (i₂ : HasBiproduct fun a : SimpleClass (VecG ℂ
        (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)) => a.out) (s : ℂ) :
      IsColourSum ℂ (VecG.twist VecG.semion) (fun a : SimpleClass _ => a.out) L s ↔
        s = 1 + Complex.I ^ L.framing 0 := by
    rw [← isColourSum_semion_knot_iff]
    refine and_congr_right fun _ => exists_congr fun n => exists_congr fun w =>
      exists_congr fun e => and_congr_right fun _ => ?_
    have hσ (a : SimpleClass (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle
        VecG.semion))) : Nonempty (VecG.single ℂ
          (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
            ((VecG.simpleClassEquiv ℂ _).symm a) ≅ a.out) := by
      obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ _).surjective a
      rw [Equiv.symm_apply_apply]
      exact (VecG.nonempty_out_simpleClassEquiv_iso _ _ _).map Iso.symm
    rw [kirbySum_eq_of_equiv (VecG.twist VecG.semion) _ _ ℂ (VecG.simpleClassEquiv ℂ _).symm
      fun a => (hσ a).some]
  have hval : (1 + Complex.I ^ L.framing 0) * x ^ ((Knot.linkingNullity L : ℤ) - ((1 : ℕ) : ℤ)) *
      premodularDim ℂ (VecG.twist VecG.semion) ^ (-(Knot.linkingNullity L : ℤ)) =
      if L.framing 0 = 0 then 1 else (1 + Complex.I ^ L.framing 0) / x := by
    rw [hN, Knot.LinkingNullitySanity.linkingNullity_knot]
    split_ifs with h
    · rw [h]
      norm_num
    · simp [div_eq_mul_inv]
  rw [← hval]
  constructor
  · rintro ⟨-, -, i₁, i₂, s, hs, rfl⟩
    rw [(key i₁ i₂ s).1 hs]
  · rintro rfl
    have := Fintype.ofEquiv _ (VecG.simpleClassEquiv ℂ
      (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion))
    exact ⟨hC, by rw [hx, hb], this, inferInstance, _, (key _ _ _).2 rfl, rfl⟩

end Published3.Broda.BrodaLinkSanity
