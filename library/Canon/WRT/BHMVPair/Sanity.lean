/-
Tests for the invariant of Blanchet, Habegger, Masbaum and Vogel of a 3-manifold with a framed
link.
-/
import Canon.WRT.BHMVPair
import Canon.WRT.Pair.Sanity
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.WRT.ChebyshevSumOdd
import Canon.Lemmas.WRT.OddLevelStabilizer
import Canon.Lemmas.WRT.PairDiagramHopf
import Canon.Lemmas.WRT.PairDiagramKnot
import Canon.Lemmas.WRT.SO3PairHopf
import Canon.Lemmas.WRT.SO3PairTools

namespace WRT.BHMVPairSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial WRT.PairSanity

/-- Value. On a diagram without components the formula gives `d⁻¹`: there are no surgery
components and the bracket of the empty diagram is `1`. -/
theorem diagramValue_of_isEmpty :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
      (c : D.Component → Bool), IsEmpty D.Component →
      WRT.IsBHMVPairValue.diagramValue p A d D o f c = d⁻¹ := by
  intro p A d D o f c hE
  have h0 : D.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))
  have hcard : Fintype.card {a // c a = true} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => isEmptyElim a.1⟩
  unfold WRT.IsBHMVPairValue.diagramValue
  rw [hcard, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  simp

/-- Value. On a diagram without crossings, which draws an unlink, the formula is `d ^ (-1 - n)`
times a product over the circles: `n` is the number of surgery circles, a surgery circle with
framing `m` contributes the bracket of the unknot with framing `m` coloured by
`Ω_p = ∑_{i < (p-1)/2} ⟨e_i⟩ e_i`, and a link circle with framing `m` contributes the Kauffman
bracket `(-A³) ^ m (-A² - A⁻²)` of the unknot with framing `m`. -/
theorem diagramValue_of_numCrossings_eq_zero :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
      (c : D.Component → Bool), D.numCrossings = 0 →
      WRT.IsBHMVPairValue.diagramValue p A d D o f c =
        d⁻¹ ^ (1 + Fintype.card {a // c a = true}) *
          ∏ a, if c a = true then WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) (f a)
            else (((-A ^ 3) ^ f a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  intro p A d D o f c h0
  unfold WRT.IsBHMVPairValue.diagramValue
  rw [LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h0, sub_zero]
  split_ifs with hca
  · unfold WRT.colouredStabilizer
    rw [WRT.neg_sq_sub_inv_sq]
  · have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
    rw [h1]
    simp

/-- Value. On a diagram all of whose components are link components the formula gives `d⁻¹` times
the Kauffman state sum of the diagram times `(-A³) ^ (f a - w a)` for every component `a`, where
`w a` is the writhe of `a`: the number `d⁻¹ ⟨L₀⟩` of a framed link in the 3-sphere. -/
theorem diagramValue_of_forall_false :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      WRT.IsBHMVPairValue.diagramValue p A d D o f (fun _ => false) =
        d⁻¹ * ((∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
          LinkPoly.bracketAt A D) := by
  intro p A d D o f
  have hcard : Fintype.card {a : D.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => Bool.noConfusion a.2⟩
  have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
  unfold WRT.IsBHMVPairValue.diagramValue
  rw [hcard, ← LinkPoly.multiBracketAt_C_mul_X, h1]
  simp

/-- Property. Changing the sign of `d`, the other square root of `-p / (A² - A⁻²)²`, multiplies
the formula on a diagram with `n` surgery components by `(-1) ^ (1 + n)`. -/
theorem diagramValue_neg :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
      (c : D.Component → Bool),
      WRT.IsBHMVPairValue.diagramValue p A (-d) D o f c =
        (-1) ^ (1 + Fintype.card {a // c a = true}) *
          WRT.IsBHMVPairValue.diagramValue p A d D o f c := by
  intro p A d D o f c
  unfold WRT.IsBHMVPairValue.diagramValue
  rw [inv_neg, neg_pow, mul_assoc]

/-- Property. A crossingless diagram that presents a pair is a presentation of signature zero
exactly when as many of its surgery circles have positive framing as have negative framing: its
linking matrix is diagonal, with the framings on the diagonal. -/
theorem isDiagram_iff_of_numCrossings_eq_zero :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool), D.numCrossings = 0 →
      WRT.IsPairDiagram D o f c M oM Λ →
        (WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ ↔
          Fintype.card {a : {a // c a = true} // 0 < f a} =
            Fintype.card {a : {a // c a = true} // f a < 0}) := by
  intro E _ _ H _ I M _ _ _ oM Λ D o f c h0 hD
  have hM : (WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a // c a = true} → _) Subtype.val =
        Matrix.of fun a b : {a // c a = true} => if a = b then f a else 0 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [WRT.framedLinkingMatrix]
    · have hab' : (a : D.Component) ≠ b := fun h => hab (Subtype.ext h)
      simp [WRT.framedLinkingMatrix, hab, hab', D.linking_of_numCrossings_eq_zero o h0]
  have hsig : (((WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a // c a = true} → _) Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
        (Fintype.card {a : {a // c a = true} // 0 < f a} : ℤ) -
          Fintype.card {a : {a // c a = true} // f a < 0} := by
    rw [hM]
    unfold Matrix.signature
    rw [Matrix.posInertia_map_intCast_of_diag, Matrix.negInertia_map_intCast_of_diag]
  unfold WRT.IsBHMVPairValue.IsDiagram
  rw [hsig]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    exact ⟨⟨Λ, Relation.EqvGen.refl _, hD⟩, by omega⟩

/-- Property. A diagram without surgery components that presents a pair, so that the manifold is
the 3-sphere, is a presentation of signature zero: the empty matrix has signature zero. -/
theorem isDiagram_of_isPairDiagram_false :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ),
      WRT.IsPairDiagram D o f (fun _ => false) M oM Λ →
        WRT.IsBHMVPairValue.IsDiagram D o f (fun _ => false) M oM Λ := by
  intro E _ _ H _ I M _ _ _ oM Λ D o f hD
  have hc : IsEmpty {a : D.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  refine ⟨⟨Λ, Relation.EqvGen.refl _, hD⟩, ?_⟩
  unfold Matrix.signature Matrix.posInertia Matrix.negInertia
  rw [Matrix.charpoly, Matrix.det_isEmpty]
  simp

/-- Property. The invariant is an invariant of the link up to isotopy: a diagram that presents a
pair with signature zero presents with it every pair whose link is isotopic to the given one, and
a value of a pair is a value of every such pair. -/
theorem isBHMVPairValue_of_isotopic :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ Λ' : Skein.FramedLink I M),
      Λ.IsotopicB Λ' →
        (∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
          WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ →
            WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ') ∧
        ∀ (p : ℕ) (A : ℂˣ) (d z : ℂ),
          WRT.IsBHMVPairValue p A d M oM Λ z → WRT.IsBHMVPairValue p A d M oM Λ' z := by
  intro E _ _ H _ I M _ _ _ oM Λ Λ' hΛ
  have key : ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ →
        WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ' := by
    rintro D o f c ⟨⟨Λ₀, h0, hD⟩, hs⟩
    exact ⟨⟨Λ₀, Relation.EqvGen.trans _ _ _ h0 hΛ, hD⟩, hs⟩
  refine ⟨key, ?_⟩
  rintro p A d z ⟨hp, h3, hA, hd, D, o, f, c, hD, hz⟩
  exact ⟨hp, h3, hA, hd, D, o, f, c, key D o f c hD, hz⟩

/-- Non-example. A diagram without components is not a presentation of a pair whose link is not
empty: a link isotopic to the empty link is empty. -/
theorem eq_empty_of_isDiagram_of_isEmpty :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] (oM : Manifold.Orientation I M)
      (Λ : Skein.FramedLink I M) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool), IsEmpty D.Component →
      WRT.IsBHMVPairValue.IsDiagram D o f c M oM Λ → Λ = ∅ := by
  rintro E _ _ H _ I M _ _ _ _ _ oM Λ D o f c hE ⟨⟨Λ₀, h0, hD⟩, -⟩
  exact h0.eq_empty_iff.1 hD.eq_empty_of_isEmpty

/-- Property. What a value says about its data: `p ≥ 3` is odd, `A` is a primitive `2p`-th root
of unity, `d` is not zero and `d² (A² - A⁻²)² = -p`. -/
theorem data_of_isBHMVPairValue :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (p : ℕ)
      (A : ℂˣ) (d z : ℂ), WRT.IsBHMVPairValue p A d M oM Λ z →
        Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧ d ≠ 0 ∧
          d ^ 2 * ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = -(p : ℂ) := by
  rintro E _ _ H _ I M _ _ _ oM Λ p A d z ⟨hp, h3, hA, hd, -⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hsum := WRT.sq_mul_sum_eval_S_sq_of_odd hA' hp h3 hAB
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsum
    exact hp0 (neg_eq_zero.1 hsum.symm)
  refine ⟨hp, h3, hA, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hd
    rcases hd with hd | hd
    · exact hp0 (neg_eq_zero.1 hd)
    · exact hne hd
  · rw [hd, div_mul_cancel₀ _ hne]

/-- Non-examples. There is no value when `p` is even, when `p = 1`, when `A = 1`, or when
`d = 0`. -/
theorem not_isBHMVPairValue :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (p : ℕ)
      (A : ℂˣ) (d z : ℂ),
      (Even p → ¬ WRT.IsBHMVPairValue p A d M oM Λ z) ∧
        ¬ WRT.IsBHMVPairValue 1 A d M oM Λ z ∧ ¬ WRT.IsBHMVPairValue p 1 d M oM Λ z ∧
        ¬ WRT.IsBHMVPairValue p A 0 M oM Λ z := by
  intro E _ _ H _ I M _ _ _ oM Λ p A d z
  refine ⟨fun hp h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (Nat.not_odd_iff_even.2 hp) (data_of_isBHMVPairValue E H I M oM Λ p A d z h).1
  · have := (data_of_isBHMVPairValue E H I M oM Λ 1 A d z h).2.1
    omega
  · obtain ⟨-, h3, hA, -⟩ := data_of_isBHMVPairValue E H I M oM Λ p 1 d z h
    have := hA.unique IsPrimitiveRoot.one
    omega
  · exact (data_of_isBHMVPairValue E H I M oM Λ p A 0 z h).2.2.2.1 rfl

/-- Property. A manifold that has a value with some link is the result of surgery on a framed
link in the 3-sphere, in the sense of `Kirby.IsSurgery`; in particular an empty manifold and the
space `ℝ³`, which is not compact, have no value. -/
theorem exists_isSurgery_of_isBHMVPairValue :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] [IsManifold I ∞ M] (oM : Manifold.Orientation I M)
      (Λ : Skein.FramedLink I M) (p : ℕ) (A : ℂˣ) (d z : ℂ),
      WRT.IsBHMVPairValue p A d M oM Λ z →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M oM) ∧
      ∀ (Λ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (p : ℕ) (A : ℂˣ) (d z : ℂ),
        ¬ WRT.IsBHMVPairValue p A d (EuclideanSpace ℝ (Fin 3))
          (Manifold.Orientation.euclidean 3) Λ z := by
  have key : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type)
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M]
      [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M] (oM : Manifold.Orientation I M)
      (Λ : Skein.FramedLink I M) (p : ℕ) (A : ℂˣ) (d z : ℂ),
      WRT.IsBHMVPairValue p A d M oM Λ z →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M oM := by
    rintro E _ _ H _ I M _ _ _ _ oM Λ p A d z ⟨-, -, -, -, D, o, f, c, ⟨⟨Λ₀, -, hD⟩, -⟩, -⟩
    exact exists_isSurgery_of_isPairValue E H I M oM Λ₀ p A _ ⟨D, o, f, c, hD, rfl⟩
  refine ⟨key, fun Λ p A d z hz => ?_⟩
  obtain ⟨n, L, hL⟩ := key _ _ _ _ _ Λ p A d z hz
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Example. The 3-sphere with the empty link has the value `d⁻¹`, for every odd `p ≥ 3`, every
primitive `2p`-th root of unity `A` and every square root `d` of `-p / (A² - A⁻²)²`; and such
`A` and `d` exist for every odd `p ≥ 3`. -/
theorem isBHMVPairValue_sphere :
    (∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
      d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
      WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) d⁻¹) ∧
      ∀ p : ℕ, Odd p → 3 ≤ p → ∃ (A : ℂˣ) (d : ℂ),
        WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) d⁻¹ := by
  have key : ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
      d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
      WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) d⁻¹ := by
    intro p A d hp h3 hA hd
    obtain ⟨D, o, f, hE, hD⟩ := WRT.exists_isPairDiagram_sphere_of_isEmpty
    exact ⟨hp, h3, hA, hd, D, o, f, fun _ => false,
      isDiagram_of_isPairDiagram_false _ _ _ _ _ _ D o f (hD _),
      (diagramValue_of_isEmpty p A d D o f _ hE).symm⟩
  refine ⟨key, fun p hp h3 => ?_⟩
  obtain ⟨A, hA⟩ := WRT.exists_isPrimitiveRoot_units (2 * p) (by omega)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) (n := 2) (by norm_num)
  exact ⟨A, d, key p A d hp h3 hA hd⟩

/-- Example. For every integer `n` the 3-sphere contains a non-empty framed link, an annulus
around an unknot whose edge links the core `n` times, presented by the round circle with the
integer `n` as a link component, and the pair has the value `d⁻¹ (-A³) ^ n (-A² - A⁻²)`, which
is `d⁻¹` times the Kauffman bracket of the unknot with framing `n`. -/
theorem isBHMVPairValue_sphere_unknot :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (Λ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty ∧
          WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
            d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
            WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
              (Manifold.sphereOrientation 3) Λ
              (d⁻¹ * ((((-A ^ 3) ^ n : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  intro n o
  obtain ⟨Λ, hne, hD, -⟩ := isPairValue_sphere_unknot n o
  have hB := isDiagram_of_isPairDiagram_false _ _ _ _ _ Λ circle o (fun _ => n) hD
  refine ⟨Λ, hne, hB, fun p A d hp h3 hA hd => ⟨hp, h3, hA, hd, circle, o, fun _ => n,
    fun _ => false, hB, ?_⟩⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hc0 : Fintype.card {a : circle.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => Bool.noConfusion a.2⟩
  rw [diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, hc0,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy]
  simp

/-- Non-example. The orientation of the manifold matters. For every integer `n ≠ 0` the 3-sphere
contains a framed link, an annulus around an unknot whose edge links the core `n` times, which the
round circle with the integer `n` presents with the standard orientation of the sphere and does not
present with the opposite orientation: a diagram of one link component and no surgery component
that presents the sphere with the opposite orientation and this link carries the integer `-n`. -/
theorem isDiagram_sphere_orientation :
    ∀ (n : ℤ) (o : circle.Orientation), n ≠ 0 →
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          ¬ WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3) Λ ∧
          ∀ (D : PD) (o' : D.Orientation) (f : D.Component → ℤ),
            Fintype.card D.Component = 1 →
              WRT.IsBHMVPairValue.IsDiagram D o' f (fun _ => false)
                  (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3) Λ →
                ∀ a, f a = -n := by
  intro n o hn
  have key : ∀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K₁ = Knot.SphereTube.greatCircle →
        ∃ T : Knot.Tube K₁, (T.corePair 0).sphereLinkingNumber 0 1 = n := by
    rintro K₁ rfl
    exact ⟨Knot.SphereTube.tube n, Knot.SphereTube.sphereLinkingNumber_corePair_tube n⟩
  obtain ⟨T, hT⟩ := key _ Kirby.greatCircle_eq_unlink_one_toSphere.symm
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    FramedDiagramSanity.isFramedDiagramOfSphere_unknot n o
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hdiag : WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := 1))) :=
    ⟨0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => n⟩, T, e, id,
      fun i => by rw [Fin.fin_one_eq_zero i]; exact hT,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩
  have hemb : (Fin.natAddEmb 0 (m := 1) : Fin 1 ↪ Fin 1) = Function.Embedding.refl _ := by
    ext i
    simp
  have hrev : ∀ (D : PD) (o' : D.Orientation) (f : D.Component → ℤ),
      Fintype.card D.Component = 1 →
        WRT.IsBHMVPairValue.IsDiagram D o' f (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3)
            (T.band (Fin.natAddEmb 0 (m := 1))) →
          ∀ a, f a = -n := by
    rintro D o' f hcard ⟨⟨Λ₀, hiso, hD⟩, -⟩ a
    rw [hD.eq_neg_sphereLinkingNumber T hcard (hemb ▸ hiso) a, hT]
  refine ⟨_, isDiagram_of_isPairDiagram_false _ _ _ _ _ _ circle o _ hdiag, fun hneg => ?_, hrev⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, -⟩ := Fintype.card_eq_one_iff.1 hcard
  have hx : n = -n := hrev circle o _ hcard hneg x
  omega

/-- Value. The framing is the linking number. Let `(P, o)` be a diagram of a knot in the 3-sphere
and let `a` be the linking number of the knot with the parallel of the band of a tube around it.
The diagram with the integer `a` presents the sphere with this band, no other integer does, and
the pair has the value `d⁻¹ (-A³) ^ (a - w) ⟨P⟩`, where `w` is the writhe and `⟨P⟩` the Kauffman
state sum of the diagram: `d⁻¹` times the Kauffman bracket of the knot with the framing `a`. -/
theorem isBHMVPairValue_sphere_knot :
    ∀ (P : PD) (o : P.Orientation)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      P.IsDiagramOfSphere o K → ∀ (T : Knot.Tube K) (f : P.Component → ℤ),
        (WRT.IsBHMVPairValue.IsDiagram P o f (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
            (T.band (Fin.natAddEmb 0 (m := 1))) ↔
          ∀ x, f x = (T.corePair 0).sphereLinkingNumber 0 1) ∧
        ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
          d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
          WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) (T.band (Fin.natAddEmb 0 (m := 1)))
            (d⁻¹ * ((((-A ^ 3) ^ ((T.corePair 0).sphereLinkingNumber 0 1 - P.writhe o) : ℂˣ) : ℂ) *
              LinkPoly.bracketAt A P)) := by
  intro P o K hP T f
  obtain ⟨K', D, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    hP.isFramedDiagramOfSphere_knot ((T.corePair 0).sphereLinkingNumber 0 1)
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hdiag : WRT.IsBHMVPairValue.IsDiagram P o (fun _ => (T.corePair 0).sphereLinkingNumber 0 1)
      (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := 1))) :=
    isDiagram_of_isPairDiagram_false _ _ _ _ _ _ P o _
      ⟨0, 1, ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩, T, e, id,
        fun i => by rw [Fin.fin_one_eq_zero i],
        ⟨e.bijective, K', D, comp, par, h1, h2, h3, h4, h5⟩,
        fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
        ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
        (Set.image_id _).symm⟩
  have hemb : (Fin.natAddEmb 0 (m := 1) : Fin 1 ↪ Fin 1) = Function.Embedding.refl _ := by
    ext i
    simp
  refine ⟨⟨?_, fun hf => (funext hf : f = _) ▸ hdiag⟩, fun p A d hp h3' hA hd =>
    ⟨hp, h3', hA, hd, P, o, _, _, hdiag, ?_⟩⟩
  · rintro ⟨⟨Λ₀, hiso, hD⟩, -⟩ x
    exact hD.eq_sphereLinkingNumber T hP.card_component (hemb ▸ hiso) x
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hP.card_component
  have hlink : P.linking o x x = P.writhe o := by
    unfold PD.linking PD.writhe
    rw [Finset.filter_true_of_mem]
    intro c _
    exact ⟨hx _, hx _⟩
  rw [diagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, hlink]

/-- Value. On the round circle with the integer `0` as a surgery component the formula gives
`d⁻² ⟨Ω_p⟩_{U₀} = d⁻² ∑_{i < (p-1)/2} ⟨e_i⟩²`, which is `1` for every odd `p ≥ 3`, every primitive
`2p`-th root of unity `A` and every square root `d` of `-p / (A² - A⁻²)²`: this is the reason for
the choice of `d`. -/
theorem diagramValue_circle_zero :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (o : circle.Orientation), Odd p → 3 ≤ p →
      IsPrimitiveRoot A (2 * p) → d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
      WRT.IsBHMVPairValue.diagramValue p A d circle o (fun _ => 0) (fun _ => true) = 1 := by
  intro p A d o hp h3 hA hd
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hsum := WRT.sq_mul_sum_eval_S_sq_of_odd hA' hp h3 hAB
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsum
    exact hp0 (neg_eq_zero.1 hsum.symm)
  have hd0 : d ^ 2 ≠ 0 := by
    rw [hd]
    exact div_ne_zero (neg_ne_zero.2 hp0) hne
  have hstab : WRT.colouredStabilizer A (Finset.range ((p - 1) / 2)) 0 = d ^ 2 := by
    rw [WRT.colouredStabilizer_eq_sum, hd, eq_div_iff hne, mul_comm, ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Units.val_inv_eq_inv_val]
  rw [diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, c1,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl, hstab]
  rw [show 1 + 1 = 2 from rfl, inv_pow, inv_mul_cancel₀ hd0]

/-- Example. The manifold `S¹ × S²`, with any orientation and with the empty link, is presented
with signature zero by the round circle with the integer `0` as a surgery component, and the
pair has the value `1`. -/
theorem isBHMVPairValue_circle_prod_sphere :
    ∀ (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (o : circle.Orientation),
      WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => 0) (fun _ => true)
          (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ ∧
        ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
          d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
          WRT.IsBHMVPairValue p A d (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ 1 := by
  intro oM o
  obtain ⟨A₀, hA₀⟩ := WRT.exists_isPrimitiveRoot_units 12 (by norm_num)
  have hA₀' : IsPrimitiveRoot (A₀ : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA₀
  have hD := (isPairValue_circle_prod_sphere 3 A₀ (by norm_num) hA₀' oM o).1
  have hB : WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => 0) (fun _ => true)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ := by
    rw [isDiagram_iff_of_numCrossings_eq_zero _ _ _ _ _ _ _ _ _ _ rfl hD]
  exact ⟨hB, fun p A d hp h3 hA hd => ⟨hp, h3, hA, hd, circle, o, fun _ => 0, fun _ => true, hB,
    (diagramValue_circle_zero p A d o hp h3 hA hd).symm⟩⟩

/-- Non-example. The round circle with the integer `1` or `-1` as a surgery component presents
the 3-sphere with the empty link, but not with signature zero: the formula of the source is not
applied to it. -/
theorem not_isDiagram_sphere_circle :
    ∀ (ε : ℤ) (o : circle.Orientation), ε = 1 ∨ ε = -1 →
      WRT.IsPairDiagram circle o (fun _ => ε) (fun _ => true)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        ¬ WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => ε) (fun _ => true)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro ε o hε
  have hD := (PairSanity.isPairDiagram_sphere_circle ε o hε).1
  refine ⟨hD, ?_⟩
  rw [isDiagram_iff_of_numCrossings_eq_zero _ _ _ _ _ _ _ _ _ _ rfl hD]
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  rcases hε with rfl | rfl
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < 1} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (1 : ℤ) < 0} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
    rw [c2, c3]
    norm_num
  · have c2 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (0 : ℤ) < -1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
    have c3 : Fintype.card {a : {a : circle.Component //
        (fun _ => true) a = true} // (-1 : ℤ) < 0} = 1 := by
      rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
    rw [c2, c3]
    norm_num

/-- Property. At `p = 3`, where `Ω₃ = e₀` is the Kirby colour of `WRT.pairDiagramValue`, and with
`d = η⁻¹` for the constant `η = (A² - A⁻²) / √(-3)` of that formula, the two formulas agree on
every diagram whose surgery components have a linking matrix of signature zero; and `η⁻¹` is a
square root of `-3 / (A² - A⁻²)²` when `A² ≠ A⁻²`. -/
theorem diagramValue_three :
    ∀ (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      ((((WRT.framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
        Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 →
        WRT.IsBHMVPairValue.diagramValue 3 A (WRT.eta 3 A)⁻¹ D o f c =
          WRT.pairDiagramValue 3 A D o f c) ∧
      ((A : ℂ) ^ 2 ≠ ((A⁻¹ : ℂˣ) : ℂ) ^ 2 →
        (WRT.eta 3 A)⁻¹ ^ 2 = -((3 : ℕ) : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) := by
  intro A D o f c
  constructor
  · intro hs
    have hl : WRT.levelColours 3 = Finset.range ((3 - 1) / 2) := by decide
    unfold WRT.IsBHMVPairValue.diagramValue WRT.pairDiagramValue
    rw [hs, hl, inv_inv]
    simp
  · intro hne
    have h := eta_values.1 3 A (by norm_num)
    have hne' : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
    have hη : WRT.eta 3 A ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact hne' (neg_eq_zero.1 h.symm)
    rw [inv_pow, eq_div_iff hne', inv_mul_eq_div, div_eq_iff hη]
    linear_combination h

/-! ### Diagrams with crossings, and surgery framings that are not zero -/

/-- Value with a crossing. On the circle with one positive kink, of writhe `1`, carrying the
integer `n` as a link component, the formula gives `d⁻¹ (-A³) ^ n (-A² - A⁻²)`, the number that
it gives on the round circle with the integer `n`: the kink enters the state sum with the factor
`-A³` and is taken off again by the exponent `n - 1`. -/
theorem diagramValue_kinkCode :
    ∀ (p : ℕ) (A : ℂˣ) (d : ℂ) (n : ℤ),
      WRT.IsBHMVPairValue.diagramValue p A d (kinkCode 0) (kinkOrientation 0) (fun _ => n)
          (fun _ => false) =
        d⁻¹ * ((((-A ^ 3) ^ n : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  intro p A d n
  have hcard : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hlink : (kinkCode 0).linking (kinkOrientation 0) x x = 1 := by
    unfold PD.linking
    rw [Finset.sum_filter, Fin.sum_univ_one, if_pos ⟨(hx _), (hx _)⟩]
    exact sign_kinkCode 0
  rw [diagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy,
    hlink, LinkPoly.bracketAt_kinkCode_zero]
  have h3 : (((-A ^ 3) ^ n : ℂˣ) : ℂ) = (((-A ^ 3) ^ (n - 1) : ℂˣ) : ℂ) * (-(A : ℂ) ^ 3) := by
    rw [show (-(A : ℂ) ^ 3) = (((-A ^ 3 : ℂˣ)) : ℂ) by simp, ← Units.val_mul, ← zpow_add_one,
      sub_add_cancel]
  rw [h3]
  ring

/-- Value with a crossing on a surgery component. At `p = 5`, where `Ω₅ = 1 + ⟨e_1⟩ e_1`, on the
circle with one positive kink carrying the integer `n` as a surgery component the formula gives
`d⁻² (1 + (-A² - A⁻²)² (-A³) ^ n)`, the number `d⁻² ⟨U_n(Ω₅)⟩` that it gives on the round circle
with the integer `n`: the colour is put on the kinked circle with `n - 1` full twists. -/
theorem diagramValue_kinkCode_surgery :
    ∀ (A : ℂˣ) (d : ℂ) (n : ℤ) (o : circle.Orientation),
      WRT.IsBHMVPairValue.diagramValue 5 A d (kinkCode 0) (kinkOrientation 0) (fun _ => n)
          (fun _ => true) =
        d⁻¹ ^ 2 * (1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ n : ℂˣ) : ℂ)) ∧
      WRT.IsBHMVPairValue.diagramValue 5 A d (kinkCode 0) (kinkOrientation 0) (fun _ => n)
          (fun _ => true) =
        WRT.IsBHMVPairValue.diagramValue 5 A d circle o (fun _ => n) (fun _ => true) := by
  intro A d n o
  have hcard : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hU : Unique (kinkCode 0).Component := ⟨⟨x⟩, hx⟩
  have hlink : ∀ a, (kinkCode 0).linking (kinkOrientation 0) a a = 1 := by
    intro a
    unfold PD.linking
    rw [Finset.sum_filter, Fin.sum_univ_one,
      if_pos ⟨(hx _).trans (hx a).symm, (hx _).trans (hx a).symm⟩]
    exact sign_kinkCode 0
  have c1 : Fintype.card {a : (kinkCode 0).Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
  have hval : WRT.IsBHMVPairValue.diagramValue 5 A d (kinkCode 0) (kinkOrientation 0) (fun _ => n)
      (fun _ => true) =
      d⁻¹ ^ 2 * (1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ n : ℂˣ) : ℂ)) := by
    unfold WRT.IsBHMVPairValue.diagramValue
    rw [c1]
    simp only [if_true, hlink]
    unfold WRT.twistedColor
    rw [show (5 - 1) / 2 = 2 from rfl, LinkPoly.multiBracketAt_linear_of_unique,
      LinkPoly.bracketAt_kinkCode_zero, WRT.neg_sq_sub_inv_sq, h1]
    have h3 : (((-A ^ 3) ^ n : ℂˣ) : ℂ) = (((-A ^ 3) ^ (n - 1) : ℂˣ) : ℂ) * (-(A : ℂ) ^ 3) := by
      rw [show (-(A : ℂ) ^ 3) = (((-A ^ 3 : ℂˣ)) : ℂ) by simp, ← Units.val_mul, ← zpow_add_one,
        sub_add_cancel]
    rw [h3, show 1 + 1 = 2 from rfl]
    congr 1
    simp [WRT.twistFactor]
    ring
  refine ⟨hval, hval.trans ?_⟩
  have hcard' : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨y, hy⟩ := Fintype.card_eq_one_iff.1 hcard'
  have c1' : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard']
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  rw [diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, c1',
    Fintype.prod_eq_single y fun z hz => absurd (hy z) hz, if_pos rfl,
    show (5 - 1) / 2 = 2 from rfl, WRT.colouredStabilizer_range_two, h1]

/-- Example with a crossing. The pair of the 3-sphere and the annulus around an unknot whose edge
links the core `n` times is presented with signature zero by the round circle with the integer
`n` and also by the circle with one positive kink, of writhe `1`, with the same integer `n`; the
number that the formula gives on the kinked diagram is a value of the pair, and it is the number
that the formula gives on the round circle. -/
theorem isBHMVPairValue_sphere_kinkCode :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        WRT.IsBHMVPairValue.IsDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          WRT.IsBHMVPairValue.IsDiagram (kinkCode 0) (kinkOrientation 0) (fun _ => n)
            (fun _ => false) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) Λ ∧
          ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 3 ≤ p → IsPrimitiveRoot A (2 * p) →
            d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
            WRT.IsBHMVPairValue p A d (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                (Manifold.sphereOrientation 3) Λ
                (WRT.IsBHMVPairValue.diagramValue p A d (kinkCode 0) (kinkOrientation 0)
                  (fun _ => n) fun _ => false) ∧
              WRT.IsBHMVPairValue.diagramValue p A d (kinkCode 0) (kinkOrientation 0)
                  (fun _ => n) (fun _ => false) =
                WRT.IsBHMVPairValue.diagramValue p A d circle o (fun _ => n) fun _ => false := by
  intro n o
  obtain ⟨Λ, hD, hK, -⟩ := isPairValue_sphere_kinkCode n o
  have hB := isDiagram_of_isPairDiagram_false _ _ _ _ _ Λ circle o (fun _ => n) hD
  have hBK := isDiagram_of_isPairDiagram_false _ _ _ _ _ Λ (kinkCode 0) (kinkOrientation 0)
    (fun _ => n) hK
  refine ⟨Λ, hB, hBK, fun p A d hp h3 hA hd => ⟨⟨hp, h3, hA, hd, _, _, _, _, hBK, rfl⟩, ?_⟩⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hc0 : Fintype.card {a : circle.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => Bool.noConfusion a.2⟩
  rw [diagramValue_kinkCode, diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, hc0,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy]
  simp

/-- Value with a surgery circle around a strand. At `p = 5`, for every root of unity `ζ` of order
`10`: on the standard code of the Hopf link whose component through the dart `0` of the first
crossing is a surgery component with framing `ε = ±1`, the other being a link component with
framing `k`, the formula gives `d⁻² ⟨U_ε(Ω₅)⟩ (-ζ³) ^ (k - ε) (-ζ² - ζ⁻²)`: the factor
`d⁻¹ ⟨U_ε(Ω₅)⟩` of the surgery circle, where `⟨U_ε(Ω₅)⟩` is the bracket of the unknot with
framing `ε` coloured by `Ω₅`, times the number that the formula gives on the round circle with
the integer `k - ε` as a link component.  Surgery on an unknot with framing `ε` gives the
3-sphere back and puts `-ε` full twists into a strand that passes through it; the linking matrix
of this diagram has the signature `ε`, not zero, and the factor `d⁻¹ ⟨U_ε(Ω₅)⟩` is what the
source avoids by taking presentations of signature zero. -/
theorem diagramValue_hopf_surgery_circle :
    ∀ (ζ : ℂˣ) (d : ℂ), orderOf ζ = 10 → ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
      ∀ (f : LinkPoly.HomflyExample.hopf.Component → ℤ) (o : circle.Orientation),
        f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = ε →
          WRT.IsBHMVPairValue.diagramValue 5 ζ d LinkPoly.HomflyExample.hopf
              Kirby.flatHopfOrientation f (fun a => decide
                (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
            d⁻¹ ^ 2 * WRT.colouredStabilizer ζ (Finset.range 2) ε *
              ((((-ζ ^ 3) ^ (f (LinkPoly.HomflyExample.hopf.componentOf
                ((0 : Fin 2), (1 : ZMod 4))) - ε) : ℂˣ) : ℂ) *
                (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
          WRT.IsBHMVPairValue.diagramValue 5 ζ d LinkPoly.HomflyExample.hopf
              Kirby.flatHopfOrientation f (fun a => decide
                (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
            d⁻¹ * WRT.colouredStabilizer ζ (Finset.range 2) ε *
              WRT.IsBHMVPairValue.diagramValue 5 ζ d circle o
                (fun _ => f (LinkPoly.HomflyExample.hopf.componentOf
                  ((0 : Fin 2), (1 : ZMod 4))) - ε) (fun _ => false) := by
  intro ζ d hζ ε hε f o hf
  have hne := LinkPoly.HomflyExample.hopf_component.1
  have h1 : WRT.twistFactor ζ 1 = -ζ ^ 3 := by simp [WRT.twistFactor]
  have c1 : Fintype.card {a : LinkPoly.HomflyExample.hopf.Component // decide
      (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = true} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨_, decide_eq_true rfl⟩,
      fun y => Subtype.ext (of_decide_eq_true y.2)⟩
  have hval : WRT.IsBHMVPairValue.diagramValue 5 ζ d LinkPoly.HomflyExample.hopf
      Kirby.flatHopfOrientation f (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) =
      d⁻¹ ^ 2 * WRT.colouredStabilizer ζ (Finset.range 2) ε *
        ((((-ζ ^ 3) ^ (f (LinkPoly.HomflyExample.hopf.componentOf
          ((0 : Fin 2), (1 : ZMod 4))) - ε) : ℂˣ) : ℂ) *
          (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
    unfold WRT.IsBHMVPairValue.diagramValue
    rw [c1, WRT.multiBracketAt_hopf_of_orderOf_eq_ten hζ hε
        (f (LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)))) _
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation,
            if_pos rfl, sub_zero]
          exact congrArg _ hf)
        (by
          show (ite _ _ _ : ℂ[X]) = _
          rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm),
            Kirby.linking_flatHopfOrientation, if_pos rfl, sub_zero]
          rfl), h1, show 1 + 1 = 2 from rfl, mul_assoc]
  refine ⟨hval, hval.trans ?_⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hc0 : Fintype.card {a : circle.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => Bool.noConfusion a.2⟩
  rw [diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, hc0,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy]
  simp
  ring

/-- Two round circles: the code without crossings with two circles. -/
def twoCircles : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 2⟩

/-- Value with surgery framings that are not zero. The code of two round circles has two
components; at `p = 5`, for every root of unity `ζ` of order `10` and every square root `d` of
`-5 / (ζ² - ζ⁻²)²`, with the integers `1` and `-1` on them as surgery components, a linking matrix
of signature zero, the formula gives `d⁻³ ⟨U₁(Ω₅)⟩ ⟨U₋₁(Ω₅)⟩ = d⁻¹`, the value of the 3-sphere
with the empty link. -/
theorem diagramValue_twoCircles :
    (∃ x y : twoCircles.Component, x ≠ y) ∧
      ∀ (ζ : ℂˣ) (d : ℂ), orderOf ζ = 10 →
        d ^ 2 = -((5 : ℕ) : ℂ) / ((ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
        ∀ (o : twoCircles.Orientation) (f : twoCircles.Component → ℤ)
          (x y : twoCircles.Component), x ≠ y → f x = 1 → f y = -1 →
          WRT.IsBHMVPairValue.diagramValue 5 ζ d twoCircles o f (fun _ => true) = d⁻¹ := by
  have hcard : Fintype.card twoCircles.Component = 2 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  refine ⟨?_, fun ζ d hζ hd o f x y hxy hfx hfy => ?_⟩
  · exact Fintype.one_lt_card_iff.1 (by rw [hcard]; norm_num)
  have huniv : (Finset.univ : Finset twoCircles.Component) = {x, y} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hxy, hcard]
  have c2 : Fintype.card {a : twoCircles.Component // (fun _ => true) a = true} = 2 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  obtain ⟨e5, hΦ⟩ := WRT.pow_five_of_orderOf_eq_ten hζ
  obtain ⟨hp, hn, -, -, -⟩ := WRT.colouredStabilizer_of_orderOf_eq_ten hζ
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  have key : ((ζ : ℂ) - (ζ : ℂ) ^ 3) * ((ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4) *
      ((ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = -5 := by
    rw [hw]
    linear_combination (5 + 5 * (ζ : ℂ) - 5 * (ζ : ℂ) ^ 5 - 5 * (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 7 +
      (ζ : ℂ) ^ 8 - 2 * (ζ : ℂ) ^ 9 + 3 * (ζ : ℂ) ^ 10 + 6 * (ζ : ℂ) ^ 11 - 3 * (ζ : ℂ) ^ 13 +
      (ζ : ℂ) ^ 15 - 2 * (ζ : ℂ) ^ 16 - 2 * (ζ : ℂ) ^ 17 + (ζ : ℂ) ^ 18 + (ζ : ℂ) ^ 19) * hΦ
  have hne : ((ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    norm_num at key
  have hd2 : ((ζ : ℂ) - (ζ : ℂ) ^ 3) * ((ζ : ℂ) ^ 2 - (ζ : ℂ) ^ 4) = d ^ 2 := by
    rw [hd, eq_div_iff hne, key]
    norm_num
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0] at hd2
    rw [hd2] at key
    norm_num at key
  rw [diagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ _ rfl, c2, huniv, Finset.prod_pair hxy,
    if_pos rfl, if_pos rfl, hfx, hfy, show (5 - 1) / 2 = 2 from rfl, hp, hn, hd2,
    show 1 + 2 = 3 from rfl]
  field_simp

/-- Example with crossings. Let `(M, o)` be an oriented 3-manifold with a diffeomorphism `φ`
onto `S¹ × S²`.  There are a knot in `M` with a tube `TK` which `φ` carries to a product, the
point with the circle coordinate `t` and the disc coordinate `w` going to `(e^{it}, ψ w)`, so
that the knot is a circle fibre, and a framed link `Λ`, the band of this tube, such that the pair
`(M, Λ)` is presented with signature zero by the standard code of the Hopf link: surgery with
framing `0` on one component gives `M` and the other component becomes the fibre.  For every odd
`p ≥ 5` the pair has the value `0`, the colour `Ω_p` on the surgery component killing the strand
that passes through it: `⟨S¹ × S², S¹ × {x}⟩_A = 0`. -/
theorem isBHMVPairValue_circle_prod_sphere_fibre :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Λ : Skein.FramedLink (𝓡 3) M)
        (f : LinkPoly.HomflyExample.hopf.Component → ℤ),
        (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
          (Λ : Set M) = Skein.bandSet (fun (j : Fin 1) (q : ℝ × ℝ) => TK j (q.1, (q.2 : ℂ))) ∧
          WRT.IsBHMVPairValue.IsDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
            (fun a => decide
              (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M o Λ ∧
          ∀ (p : ℕ) (A : ℂˣ) (d : ℂ), Odd p → 5 ≤ p → IsPrimitiveRoot A (2 * p) →
            d ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 →
            WRT.IsBHMVPairValue p A d M o Λ 0 := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, ψ, f, hψ, hf, hdiag⟩ := WRT.exists_isPairDiagram_circle_prod_sphere_fibre M o φ
  have hne := LinkPoly.HomflyExample.hopf_component.1
  have hc : ∀ a : LinkPoly.HomflyExample.hopf.Component,
      decide (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) = true ↔
        a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) :=
    fun a => decide_eq_true_iff
  have hB : WRT.IsBHMVPairValue.IsDiagram LinkPoly.HomflyExample.hopf Kirby.flatHopfOrientation f
      (fun a => decide
        (a = LinkPoly.HomflyExample.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) M o
      (TK.band (Function.Embedding.refl (Fin 1))) := by
    refine ⟨⟨_, Relation.EqvGen.refl _, hdiag⟩, ?_⟩
    unfold Matrix.signature
    rw [WRT.posInertia_submatrix_of_forall_iff _ _ _ _ hc,
      WRT.negInertia_submatrix_of_forall_iff _ _ _ _ hc, hf]
    simp
  refine ⟨K, TK, ψ, TK.band (Function.Embedding.refl (Fin 1)), f, hψ, rfl, hB,
    fun p A d hp h5 hA hd => ⟨hp, by omega, hA, hd, _, _, _, _, hB, ?_⟩⟩
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA
  have key := WRT.sum_eval_S_mul_eval_S_eq_zero_of_odd hA' hp (Units.mul_inv A) (j := 1) le_rfl
    (by omega)
  have hzero : (WRT.twistedColor A (Finset.range ((p - 1) / 2)) 0).eval
      (-(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4) = 0 := by
    unfold WRT.twistedColor
    rw [eval_finsetSum, ← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, zpow_zero, Units.val_one, mul_one, WRT.neg_sq_sub_inv_sq]
  have hf' : f (LinkPoly.HomflyExample.hopf.componentOf
      (LinkPoly.HomflyExample.hopfCrossing 0, 0)) = 0 := hf
  unfold WRT.IsBHMVPairValue.diagramValue
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one A _ (by
    show (ite _ _ _ : ℂ[X]).support ⊆ {1}
    rw [if_neg (by rw [decide_eq_true_iff]; exact fun h => hne h.symm)]
    exact support_C_mul_X_subset _)]
  show (0 : ℂ) = _ * ((ite _ _ _ : ℂ[X]).eval _ * _)
  rw [if_pos (by rw [decide_eq_true_iff]; rfl), Kirby.linking_flatHopfOrientation, if_pos rfl,
    sub_zero, hf', hzero, zero_mul, mul_zero]

end WRT.BHMVPairSanity
