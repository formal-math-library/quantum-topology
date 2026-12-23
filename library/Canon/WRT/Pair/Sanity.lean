/-
Tests for the quantum invariants of a 3-manifold with a framed link.
-/
import Canon.WRT.Pair
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Skein.TubeBand
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.WRT.Bracket.Sanity
import Canon.Diagram.FramedDiagram.Sanity
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.WRT.OddLevelPair
import Canon.Lemmas.WRT.PairDiagramKnot

namespace WRT.PairSanity

open scoped Manifold ContDiff
open Metric Diagram Polynomial

/-- The round circle: the code without crossings with one circle. -/
def circle : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩

/-- Value. On a diagram without components the formula gives `η`: there are no surgery
components, the signature of the empty matrix is `0`, and the bracket of the empty diagram
is `1`. -/
theorem pairDiagramValue_of_isEmpty :
    ∀ (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
      (c : D.Component → Bool), IsEmpty D.Component →
      WRT.pairDiagramValue p A D o f c = WRT.eta p A := by
  intro p A D o f c hE
  have h0 : D.numCrossings = 0 := by
    by_contra h
    exact isEmptyElim (D.componentOf ((⟨0, by omega⟩ : Fin D.numCrossings), 0))
  have hc : IsEmpty {a // c a = true} := ⟨fun a => isEmptyElim a.1⟩
  have hcard : Fintype.card {a // c a = true} = 0 := Fintype.card_eq_zero
  have hsig : (((WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a // c a = true} → _) Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    unfold Matrix.signature Matrix.posInertia Matrix.negInertia
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    simp
  unfold WRT.pairDiagramValue
  rw [hcard, hsig, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  simp

/-- Example. The 3-sphere with the empty link has the value `η`, for every `p` and every unit
`A`: it is presented by the empty diagram, surgery on the link without components being the
sphere itself. -/
theorem isPairValue_sphere :
    ∀ (p : ℕ) (A : ℂˣ),
      WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (WRT.eta p A) := by
  intro p A
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 :=
    ⟨(Knot.unlink 0).toSphere, fun i => i.elim0⟩
  obtain ⟨D, o, f, K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    WRT.exists_isFramedDiagramOfSphere L
  have hE : IsEmpty D.Component := e.isEmpty
  have T : Knot.Tube L.toLink := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 0 i))
  refine ⟨D, o, f, fun _ => false, ⟨0, 0, L, T, e, id, fun i => i.elim0,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩, fun a => isEmptyElim a,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    ?_⟩, (pairDiagramValue_of_isEmpty p A D o f _ hE).symm⟩
  simp [Skein.bandSet]

/-- Property. A manifold that has a value with some link is the result of surgery on a framed
link in the 3-sphere, in the sense of `Kirby.IsSurgery`: the surgery components of a diagram that
presents the pair form such a link. -/
theorem exists_isSurgery_of_isPairValue :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] [IsManifold I ∞ M] (oM : Manifold.Orientation I M)
      (Λ : Skein.FramedLink I M) (p : ℕ) (A : ℂˣ) (z : ℂ), WRT.IsPairValue p A M oM Λ z →
        ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          Kirby.IsSurgery L M oM := by
  rintro E _ _ H _ I M _ _ _ _ oM Λ p A z
    ⟨D, o, f, c, ⟨k, l, L, T, e, g, hfr, -, -, ⟨h, ha, hb, hc⟩, -⟩, -⟩
  refine ⟨k, ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (Fin.castAdd l i)⟩,
    inferInstance,
    T.relabel (Fin.castAddEmb l) (fun _ => false), fun i => ?_, h, g, ha, hb, hc⟩
  exact (Knot.Tube.sphereLinkingNumber_corePair_relabel T (Fin.castAddEmb l) (fun _ => false)
    i).trans (hfr (Fin.castAdd l i))

/-- Non-example. An empty manifold has no value, whatever the link: it is not the result of
surgery on a framed link. -/
theorem not_isPairValue_of_isEmpty :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [IsEmpty M] (oM : Manifold.Orientation (𝓡 3) M)
      (Λ : Skein.FramedLink (𝓡 3) M) (p : ℕ) (A : ℂˣ) (z : ℂ), ¬ WRT.IsPairValue p A M oM Λ z := by
  intro M _ _ _ _ oM Λ p A z hz
  obtain ⟨n, L, hL⟩ := exists_isSurgery_of_isPairValue _ _ _ M oM Λ p A z hz
  exact Kirby.not_isSurgery_of_isEmpty hL

/-- Non-example. The space `ℝ³`, which is not compact, has no value, whatever the link. -/
theorem not_isPairValue_euclidean :
    ∀ (Λ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (p : ℕ) (A : ℂˣ) (z : ℂ),
      ¬ WRT.IsPairValue p A (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) Λ z := by
  intro Λ p A z hz
  obtain ⟨n, L, hL⟩ := exists_isSurgery_of_isPairValue _ _ _ _ _ Λ p A z hz
  exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Property. With the empty link, the values are exactly the numbers that the formula gives,
every component being a surgery component, on the surgery diagrams of the manifold in the sense
of `WRT.IsSurgeryDiagram`: the diagrams on which the invariant `WRT.IsValue` of the manifold is
computed. -/
theorem isPairValue_empty_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] (oM : Manifold.Orientation I M) (p : ℕ)
      (A : ℂˣ) (z : ℂ), WRT.IsPairValue p A M oM (∅ : Skein.FramedLink I M) z ↔
        ∃ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
          WRT.IsSurgeryDiagram D o f M oM ∧ z = WRT.pairDiagramValue p A D o f fun _ => true := by
  intro E _ _ H _ I M _ _ _ _ _ oM p A z
  constructor
  · rintro ⟨D, o, f, c, ⟨k, l, L, T, e, g, hfr, ⟨he, K, P, comp, par, h1, h2, h3, h4, h5⟩, hc,
      ⟨h, ha, hb, hcc⟩, hΛ⟩, hz⟩
    obtain rfl : l = 0 := by
      by_contra hl
      have hmem : g (T (Fin.natAdd k ⟨0, Nat.pos_of_ne_zero hl⟩) (0, ((0 : ℝ) : ℂ))) ∈
          g '' Skein.bandSet fun (j : Fin l) (q : ℝ × ℝ) =>
            T (Fin.natAdd k j) (q.1, (q.2 : ℂ)) :=
        Set.mem_image_of_mem g ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩
      rw [← hΛ] at hmem
      exact hmem
    have hc' : c = fun _ => true := funext fun a => (hc a).2 ⟨e a, rfl⟩
    exact ⟨D, o, f, ⟨k, L, ⟨K, P, comp, par, Equiv.ofBijective e he, h1, h2, h3, h4, h5⟩,
      inferInstance, T, hfr, h, g, ha, hb, hcc⟩, by rw [hz, hc']⟩
  · rintro ⟨D, o, f, ⟨n, L, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, -, T, hfr, h, g, ha,
      hb, hc⟩, rfl⟩
    refine ⟨D, o, f, fun _ => true, ⟨n, 0, L, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩, rfl⟩
    simp [Skein.bandSet]

/-- Value. The colours of the Kirby colour: for `p = 2r` even they are `0, …, r - 2`; for odd `p`
they are the even numbers up to `p - 3`, so `{0}` for `p = 3`, `{0, 2}` for `p = 5` and
`{0, 2, 4}` for `p = 7`. -/
theorem levelColours_values :
    (∀ r : ℕ, WRT.levelColours (2 * r) = Finset.range (r - 1)) ∧
      WRT.levelColours 3 = {0} ∧ WRT.levelColours 5 = {0, 2} ∧ WRT.levelColours 7 = {0, 2, 4} := by
  refine ⟨fun r => ?_, by decide, by decide, by decide⟩
  unfold WRT.levelColours
  rw [if_pos (even_two_mul r), Nat.mul_div_cancel_left r (by norm_num)]

/-- Value. For `p ≥ 1` the constant `η` has `p η² = -(A² - A⁻²)²`; at `p = 4` and a primitive
eighth root of unity `A` with `A² = i` it is `1`, and with `A² = -i` it is `-1`. -/
theorem eta_values :
    (∀ (p : ℕ) (A : ℂˣ), 1 ≤ p →
        (p : ℂ) * WRT.eta p A ^ 2 = -((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2) ∧
      (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.I → WRT.eta 4 A = 1) ∧
      ∀ A : ℂˣ, (A : ℂ) ^ 2 = -Complex.I → WRT.eta 4 A = -1 := by
  have hsq : ∀ p : ℕ, ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    intro p
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have h4 : ((Real.sqrt ((4 : ℕ) : ℝ) : ℝ) : ℂ) = 2 := by
    have : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show (((4 : ℕ) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    norm_num
  have hinv : ∀ A : ℂˣ, ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = ((A : ℂ) ^ 2)⁻¹ := by
    intro A
    rw [Units.val_inv_eq_inv_val, inv_pow]
  refine ⟨fun p A hp => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hs0 : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
      intro h0
      apply hp0
      rw [← hsq p, h0]
      simp
    unfold WRT.eta
    rw [div_pow, mul_pow, Complex.I_sq, hsq p]
    field_simp
  · unfold WRT.eta
    rw [hinv, hA, h4, Complex.inv_I]
    field_simp
    ring
  · unfold WRT.eta
    rw [hinv, hA, h4, inv_neg, Complex.inv_I]
    field_simp
    ring

/-- Value. On a diagram without crossings, which draws an unlink, the formula is
`η ^ (1 + n) κ ^ (-(n₊ - n₋))` times a product over the circles: `n` is the number of surgery
circles, `n₊` and `n₋` are the numbers of surgery circles with positive and with negative
framing, a surgery circle with framing `m` contributes the bracket of the unknot with framing `m`
coloured by the Kirby colour, and a link circle with framing `m` contributes the Kauffman bracket
`(-A³) ^ m (-A² - A⁻²)` of the unknot with framing `m`. -/
theorem pairDiagramValue_of_numCrossings_eq_zero :
    ∀ (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ)
      (c : D.Component → Bool), D.numCrossings = 0 →
      WRT.pairDiagramValue p A D o f c =
        WRT.eta p A ^ (1 + Fintype.card {a // c a = true}) *
          WRT.kappa p A ^ (-((Fintype.card {a : {a // c a = true} // 0 < f a} : ℤ) -
            Fintype.card {a : {a // c a = true} // f a < 0})) *
          ∏ a, if c a = true then WRT.colouredStabilizer A (WRT.levelColours p) (f a)
            else (((-A ^ 3) ^ f a : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  intro p A D o f c h0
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
  unfold WRT.pairDiagramValue
  rw [hsig, LinkPoly.multiBracketAt_of_numCrossings_eq_zero A D h0]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h0, sub_zero]
  split_ifs with hca
  · unfold WRT.colouredStabilizer
    rw [WRT.neg_sq_sub_inv_sq]
  · have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
    rw [h1]
    simp

/-- Value. At `p = 6` and a primitive twelfth root of unity `A` the Kirby colour is `1 - z`, the
bracket of the unknot with framing `1` coloured by it is `1 - A³`, and so `κ = η (1 - A³)`. -/
theorem kappa_six :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 12 → WRT.kappa 6 A = WRT.eta 6 A * (1 - (A : ℂ) ^ 3) := by
  intro A hA
  have h := BracketSanity.colouredStabilizer_three ℂ A hA 1
  have hl : WRT.levelColours 6 = Finset.range (3 - 1) := by decide
  have e : (((-A ^ 3) ^ (1 : ℤ) : ℂˣ) : ℂ) = -(A : ℂ) ^ 3 := by simp
  unfold WRT.kappa
  rw [hl, h, e]
  ring

/-- Property. For `p = 2r`, `r ≥ 2`, and `A` a primitive `4r`-th root of unity, the constants
`η` and `κ` are not zero and `η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1`, the brackets being those of the unknots
with framing `1` and `-1` coloured by the Kirby colour. -/
theorem eta_sq_mul_colouredStabilizer :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      WRT.eta (2 * r) A ≠ 0 ∧ WRT.kappa (2 * r) A ≠ 0 ∧
        WRT.eta (2 * r) A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours (2 * r)) 1 *
          WRT.colouredStabilizer A (WRT.levelColours (2 * r)) (-1) = 1 := by
  intro r A hr hA
  obtain ⟨hmul, hsq, hp, hn⟩ := BracketSanity.colouredStabilizer_mul ℂ A r hr hA
  have hη := eta_values.1 (2 * r) A (by omega)
  have hr0 : ((2 * r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [levelColours_values.1 r]
  have hkey : WRT.eta (2 * r) A ^ 2 * WRT.colouredStabilizer A (Finset.range (r - 1)) 1 *
      WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) = 1 := by
    apply mul_left_cancel₀ hr0
    rw [mul_assoc, hmul, ← mul_assoc, hη, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (-1 : ℂ) * hsq
  have hη0 : WRT.eta (2 * r) A ≠ 0 := by
    intro h0
    rw [h0] at hkey
    simp at hkey
  refine ⟨hη0, ?_, hkey⟩
  unfold WRT.kappa
  rw [levelColours_values.1 r]
  exact mul_ne_zero hη0 hp

/-- Example. The round circle with the integer `1` or `-1`, as a surgery component, presents the
3-sphere with the empty link: surgery on the unknot with framing `±1` gives the 3-sphere.  For
`p = 2r`, `r ≥ 2`, and `A` a primitive `4r`-th root of unity the formula gives `η` on it, as on
the empty diagram: the value does not depend on the presentation. -/
theorem isPairDiagram_sphere_circle :
    ∀ (ε : ℤ) (o : circle.Orientation), ε = 1 ∨ ε = -1 →
      WRT.IsPairDiagram circle o (fun _ => ε) (fun _ => true)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
          WRT.pairDiagramValue (2 * r) A circle o (fun _ => ε)
            (fun _ => true) = WRT.eta (2 * r) A := by
  intro ε o hε
  constructor
  · obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
      FramedDiagramSanity.isFramedDiagramOfSphere_unknot ε o
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere hε
    refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => ε⟩, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]
  · intro r A hr hA
    obtain ⟨hη, hκ, hkey⟩ := eta_sq_mul_colouredStabilizer r A hr hA
    have hcard : Fintype.card circle.Component = 1 :=
      PD.card_component_of_numCrossings_eq_zero _ rfl
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
    have c1 : Fintype.card
        {a : circle.Component // (fun _ => true) a = true} = 1 := by
      rw [← hcard]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
    rw [pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl, c1,
      Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl]
    have hκ' : WRT.kappa (2 * r) A =
        WRT.eta (2 * r) A * WRT.colouredStabilizer A (WRT.levelColours (2 * r)) 1 := rfl
    rcases hε with rfl | rfl
    · have c2 : Fintype.card {a : {a : circle.Component //
          (fun _ => true) a = true} // (0 : ℤ) < 1} = 1 := by
        rw [← c1]
        exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
      have c3 : Fintype.card {a : {a : circle.Component //
          (fun _ => true) a = true} // (1 : ℤ) < 0} = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
      rw [c2, c3]
      have hs : WRT.colouredStabilizer A (WRT.levelColours (2 * r)) 1 ≠ 0 := by
        intro h0
        rw [hκ', h0, mul_zero] at hκ
        exact hκ rfl
      rw [hκ']
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, zpow_neg, zpow_one]
      field_simp
    · have c2 : Fintype.card {a : {a : circle.Component //
          (fun _ => true) a = true} // (0 : ℤ) < -1} = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
      have c3 : Fintype.card {a : {a : circle.Component //
          (fun _ => true) a = true} // (-1 : ℤ) < 0} = 1 := by
        rw [← c1]
        exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => by norm_num)
      rw [c2, c3, hκ']
      simp only [Nat.cast_one, Nat.cast_zero, zero_sub, neg_neg, zpow_one]
      linear_combination WRT.eta (2 * r) A * hkey

/-- Example. For every integer `n` the 3-sphere contains a non-empty framed link, an annulus
around an unknot whose edge links the core `n` times, such that the round circle with the integer
`n` as a link component presents the sphere with this link; for every `p` and every unit `A` the
pair has the value `η (-A³) ^ n (-A² - A⁻²)`, which is `η` times the Kauffman bracket of the
unknot with framing `n`. -/
theorem isPairValue_sphere_unknot :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (Λ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty ∧
          WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          ∀ (p : ℕ) (A : ℂˣ),
            WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
              (Manifold.sphereOrientation 3) Λ
              (WRT.eta p A *
                ((((-A ^ 3) ^ n : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))) := by
  intro n o
  have key : ∀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K₁ = Knot.SphereTube.greatCircle →
        ∃ T : Knot.Tube K₁, ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = n := by
    rintro K₁ rfl
    exact ⟨Knot.SphereTube.tube n, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube n⟩
  obtain ⟨T, hT⟩ := key _ Kirby.greatCircle_eq_unlink_one_toSphere.symm
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    FramedDiagramSanity.isFramedDiagramOfSphere_unknot n o
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hdiag : WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := 1))) :=
    ⟨0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => n⟩, T, e, id, hT,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩
  refine ⟨T.band (Fin.natAddEmb 0 (m := 1)), ⟨T 0 (0, ((0 : ℝ) : ℂ)), 0, 0, 0, by simp, rfl⟩,
    hdiag, fun p A => ?_⟩
  refine ⟨circle, o, fun _ => n, fun _ => false, hdiag, ?_⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hE : IsEmpty {a : circle.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  rw [pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy]
  simp

/-- Property. The relation `WRT.IsFramedDiagramVia` is the relation
`Diagram.PD.IsFramedDiagramOfSphere` with the matching of the components named: a diagram is a
diagram of a framed link in the 3-sphere exactly when it is one through some matching. -/
theorem exists_isFramedDiagramVia_iff :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      (∃ e, WRT.IsFramedDiagramVia P o f e L) ↔ P.IsFramedDiagramOfSphere o f L := by
  intro k P o f L
  constructor
  · rintro ⟨e, hbij, K, D, comp, par, h⟩
    exact ⟨K, D, comp, par, Equiv.ofBijective e hbij, h⟩
  · rintro ⟨K, D, comp, par, e, h⟩
    exact ⟨e, e.bijective, K, D, comp, par, h⟩

/-- Property. The matching of a diagram of a framed link in the 3-sphere carries the linking
numbers of the diagram, the sums of the signs of the crossings of one component over another,
to the linking numbers of the components of the link that they draw. -/
theorem linking_eq_of_isFramedDiagramVia :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ) (e : P.Component → Fin k)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      WRT.IsFramedDiagramVia P o f e L → ∀ a b, a ≠ b →
        P.linking o a b = L.toLink.sphereLinkingNumber (e a) (e b) := by
  rintro k P o f e L ⟨hbij, K, D, comp, par, hiso, hproj, hmark, hcomp, -⟩ a b hab
  rw [Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso,
    ← hmark.sum_sign_over_eq hproj (hbij.injective.ne hab)]
  unfold PD.linking
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [← hcomp, ← hcomp, hbij.injective.eq_iff, hbij.injective.eq_iff]
  rfl

/-- Property. Comparison with the invariant normalised by `τ(S³) = 1`: on a surgery diagram
without link components, at `p = 2r` and a primitive `4r`-th root of unity `A`, the formula is
`η ^ (1 + n - σ₊ - σ₋)` times the number `WRT.diagramInvariant A r` of the diagram, where `n` is
the number of components and `σ₊`, `σ₋` are the numbers of positive and of negative eigenvalues
of the linking matrix. -/
theorem pairDiagramValue_mul_eta_pow :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
        WRT.pairDiagramValue (2 * r) A D o f (fun _ => true) *
            WRT.eta (2 * r) A ^
              (((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia +
                ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia) =
          WRT.eta (2 * r) A ^ (1 + Fintype.card D.Component) *
            WRT.diagramInvariant A r D o f := by
  intro r A hr hA D o f
  obtain ⟨hη, hκ, hkey⟩ := eta_sq_mul_colouredStabilizer r A hr hA
  have hlev : WRT.levelColours (2 * r) = Finset.range (r - 1) := levelColours_values.1 r
  have hcard : Fintype.card {a : D.Component // (fun _ => true) a = true} =
      Fintype.card D.Component :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have hsig : (((WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a : D.Component // (fun _ => true) a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature =
      ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature :=
    Matrix.signature_reindex (Equiv.subtypeUnivEquiv fun a => rfl).symm
      ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ))
  have hκ' : WRT.kappa (2 * r) A =
      WRT.eta (2 * r) A * WRT.colouredStabilizer A (WRT.levelColours (2 * r)) 1 := rfl
  have hS : (LinkPoly.multiBracketAt A D fun a =>
      if (fun _ => true) a = true then
        WRT.twistedColor A (WRT.levelColours (2 * r)) (f a - D.linking o a a)
      else C (((WRT.twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X) =
      WRT.colouredSum A (Finset.range (r - 1)) D o f := by
    rw [hlev]
    rfl
  unfold WRT.pairDiagramValue WRT.diagramInvariant
  rw [hcard, hsig, hS, if_neg (by omega), hκ']
  rw [hlev] at hkey hκ' ⊢
  unfold Matrix.signature
  set x := WRT.eta (2 * r) A
  set y := WRT.colouredStabilizer A (Finset.range (r - 1)) 1
  set z := WRT.colouredStabilizer A (Finset.range (r - 1)) (-1)
  set S := WRT.colouredSum A (Finset.range (r - 1)) D o f
  set a := ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia
  set b := ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia
  have hy : y ≠ 0 := by
    intro h0
    rw [hκ', h0, mul_zero] at hκ
    exact hκ rfl
  have hb : (x ^ 2 * y * z) ^ b = 1 := by rw [hkey, one_pow]
  have hxy : x * y ≠ 0 := mul_ne_zero hη hy
  have hz' : z ^ b = ((x ^ 2 * y) ^ b)⁻¹ := by
    rw [mul_pow] at hb
    exact eq_inv_of_mul_eq_one_right hb
  rw [neg_sub, zpow_sub₀ hxy, zpow_natCast, zpow_natCast, hz']
  field_simp
  ring

/-- Value. At the root of unity `A = exp (π i / p)` of order `2p`, `p ≥ 1`, the constant `η` is
the real number `2 sin (2π / p) / √p`. -/
theorem eta_exp :
    ∀ (p : ℕ) (A : ℂˣ), 1 ≤ p → (A : ℂ) = Complex.exp (Real.pi * Complex.I / p) →
      WRT.eta p A = ((2 * Real.sin (2 * Real.pi / p) / Real.sqrt p : ℝ) : ℂ) := by
  intro p A hp hA
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hA2 : (A : ℂ) ^ 2 = Complex.exp (((2 * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hAi : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 =
      Complex.exp (-(((2 * Real.pi / p : ℝ) : ℂ) * Complex.I)) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hA2, Complex.exp_neg]
  have hs : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination (Complex.exp ((θ : ℂ) * Complex.I) -
      Complex.exp (-((θ : ℂ) * Complex.I))) * Complex.I_sq
  have hsq : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg p)]
    exact_mod_cast (by omega : p ≠ 0)
  unfold WRT.eta
  rw [hA2, hAi, hs]
  push_cast
  field_simp

/-- Value. At `p ≥ 1` and the root of unity `A = exp (π i / p)` of order `2p` the 3-sphere with
the empty link has the value `2 sin (2π/p) / √p`; for `p = r` odd this is the constant `η'_r`
of the `SO(3)` theory in closed form. -/
theorem isPairValue_sphere_exp :
    ∀ (p : ℕ) (A : ℂˣ), 1 ≤ p → (A : ℂ) = Complex.exp (Real.pi * Complex.I / p) →
      WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        ((2 * Real.sin (2 * Real.pi / p) / Real.sqrt p : ℝ) : ℂ) := by
  intro p A hp hA
  have h := isPairValue_sphere p A
  rwa [eta_exp p A hp hA] at h

/-- Value. The `SU(2)` theory on the 3-sphere: at `p = 2r`, `r ≥ 1`, and the root of unity
`A = exp (π i / (2r))` of order `4r`, the 3-sphere with the empty link has the value
`√(2/r) sin (π/r)`, the constant `η_r` in closed form. -/
theorem isPairValue_sphere_two_mul :
    ∀ (r : ℕ) (A : ℂˣ), 1 ≤ r → (A : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * r)) →
      WRT.IsPairValue (2 * r) A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3)
        (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        ((Real.sqrt (2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ) := by
  intro r A hr hA
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h2 : Real.sqrt ((2 * r : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt r := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  have h3 : Real.sqrt (2 / r) = Real.sqrt 2 / Real.sqrt r := Real.sqrt_div (by norm_num) _
  have h4 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h5 : 2 * Real.pi / ((2 * r : ℕ) : ℝ) = Real.pi / r := by
    push_cast
    field_simp
  have hr1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
  have h21 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have key : 2 * Real.sin (2 * Real.pi / ((2 * r : ℕ) : ℝ)) / Real.sqrt ((2 * r : ℕ) : ℝ) =
      Real.sqrt (2 / r) * Real.sin (Real.pi / r) := by
    rw [h5, h2, h3]
    field_simp
    linear_combination (-Real.sin (Real.pi / r)) * h4
  have h := isPairValue_sphere_exp (2 * r) A (by omega) (by rw [hA]; push_cast; rfl)
  rwa [key] at h

/-- Value. The `SU(2)` theory at `r = 2`, where `η_r = √(2/r) sin (π/r) = 1`: at `p = 4` and a
primitive eighth root of unity `A` the 3-sphere with the empty link has the value `1` when
`A² = i`, and at the conjugate roots, where `A² = -i`, it has the value `-1`. -/
theorem isPairValue_sphere_four :
    (∀ A : ℂˣ, (A : ℂ) ^ 2 = Complex.I →
        WRT.IsPairValue 4 A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 1) ∧
      ∀ A : ℂˣ, (A : ℂ) ^ 2 = -Complex.I →
        WRT.IsPairValue 4 A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3)
          (∅ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (-1) := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · have h := isPairValue_sphere 4 A
    rwa [eta_values.2.1 A hA] at h
  · have h := isPairValue_sphere 4 A
    rwa [eta_values.2.2 A hA] at h

/-- Value. The stated default at `p = 0`, where the constant `η` is `0`: every value of every
pair is `0`. -/
theorem eq_zero_of_isPairValue_zero :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (A : ℂˣ)
      (z : ℂ), WRT.IsPairValue 0 A M oM Λ z → z = 0 := by
  rintro E _ _ H _ I M _ _ _ oM Λ A z ⟨D, o, f, c, -, rfl⟩
  have h0 : WRT.eta 0 A = 0 := by simp [WRT.eta]
  unfold WRT.pairDiagramValue
  rw [h0, zero_pow (by omega), zero_mul, zero_mul]

/-- Value. A value computed through a surgery component.  The round circle with the integer `1`
or `-1` as a surgery component presents the 3-sphere with the empty link, so the number that the
formula gives on it is a value of this pair; at `p = 2r`, `r ≥ 2`, and a primitive `4r`-th root
of unity `A` this number is `η² κ ^ (-ε) ⟨ω⟩_{U_ε}`, with `1 + n(L) = 2`, signature `ε` and the
Kirby colour on the unknot with framing `ε`, and it is `η`, the value on the empty diagram. -/
theorem isPairValue_sphere_circle :
    ∀ (ε : ℤ) (o : circle.Orientation), ε = 1 ∨ ε = -1 →
      ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
        WRT.IsPairValue (2 * r) A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) ∅
            (WRT.pairDiagramValue (2 * r) A circle o (fun _ => ε) fun _ => true) ∧
          WRT.pairDiagramValue (2 * r) A circle o (fun _ => ε) (fun _ => true) =
            WRT.eta (2 * r) A ^ 2 * WRT.kappa (2 * r) A ^ (-ε) *
              WRT.colouredStabilizer A (WRT.levelColours (2 * r)) ε ∧
          WRT.eta (2 * r) A ^ 2 * WRT.kappa (2 * r) A ^ (-ε) *
              WRT.colouredStabilizer A (WRT.levelColours (2 * r)) ε = WRT.eta (2 * r) A := by
  intro ε o hε r A hr hA
  obtain ⟨hdiag, hval⟩ := isPairDiagram_sphere_circle ε o hε
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have hform : WRT.pairDiagramValue (2 * r) A circle o (fun _ => ε) (fun _ => true) =
      WRT.eta (2 * r) A ^ 2 * WRT.kappa (2 * r) A ^ (-ε) *
        WRT.colouredStabilizer A (WRT.levelColours (2 * r)) ε := by
    rw [pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl, c1,
      Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl]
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
  exact ⟨⟨circle, o, fun _ => ε, fun _ => true, hdiag, rfl⟩, hform,
    hform.symm.trans (hval r A hr hA)⟩

/-- Value. The manifold `S¹ × S²`, with any orientation and with the empty link, is presented by
the round circle with the integer `0` as a surgery component, and at `p = 2r`, `r ≥ 2`, and a
primitive `4r`-th root of unity `A` the formula on it, `η² ⟨ω⟩_{U₀}`, is `1`: the pair has the
value `1`. -/
theorem isPairValue_circle_prod_sphere :
    ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      ∀ (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (o : circle.Orientation),
        WRT.IsPairDiagram circle o (fun _ => 0) (fun _ => true)
            (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ ∧
          WRT.IsPairValue (2 * r) A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ 1 := by
  intro r A hr hA oM o
  have hdiag : WRT.IsPairDiagram circle o (fun _ => 0) (fun _ => true)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ := by
    obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
      FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere_zero oM
    refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]
  refine ⟨hdiag, circle, o, fun _ => 0, fun _ => true, hdiag, ?_⟩
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have c2 : Fintype.card {a : {a : circle.Component //
      (fun _ => true) a = true} // (0 : ℤ) < 0} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => absurd a.2 (by norm_num)⟩
  obtain ⟨-, hsq, -, -⟩ := BracketSanity.colouredStabilizer_mul ℂ A r hr hA
  have hη := eta_values.1 (2 * r) A (by omega)
  have hr0 : ((2 * r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : WRT.eta (2 * r) A ^ 2 * WRT.colouredStabilizer A (Finset.range (r - 1)) 0 = 1 := by
    have h2r : ((2 * r : ℕ) : ℂ) = 2 * (r : ℂ) := by push_cast; ring
    apply mul_left_cancel₀ hr0
    rw [h2r] at hη ⊢
    linear_combination WRT.colouredStabilizer A (Finset.range (r - 1)) 0 * hη - hsq
  rw [pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl, c1, c2,
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl, levelColours_values.1 r]
  simp only [Nat.cast_zero, sub_zero, neg_zero, zpow_zero, mul_one]
  exact key.symm

/-- Value. On the round circle with the integer `n` as a surgery component the formula gives
`η² κ ^ (-sign n) ⟨ω⟩_{U_n}`: there is one surgery component, the signature of the matrix `(n)`
is the sign of `n`, and the last factor is the bracket of the unknot with framing `n` coloured
by the Kirby colour. -/
theorem pairDiagramValue_circle :
    ∀ (p : ℕ) (A : ℂˣ) (o : circle.Orientation) (n : ℤ),
      WRT.pairDiagramValue p A circle o (fun _ => n) (fun _ => true) =
        WRT.eta p A ^ 2 * WRT.kappa p A ^ (-(SignType.sign n : ℤ)) *
          WRT.colouredStabilizer A (WRT.levelColours p) n := by
  intro p A o n
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have c1 : Fintype.card {a : circle.Component // (fun _ => true) a = true} = 1 := by
    rw [← hcard]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => rfl)
  have c2 : ∀ q : Prop, [Decidable q] → Fintype.card {_a : {a : circle.Component //
      (fun _ => true) a = true} // q} = if q then 1 else 0 := by
    intro q _
    split_ifs with h
    · rw [← c1]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => h)
    · exact Fintype.card_eq_zero_iff.2 ⟨fun a => h a.2⟩
  rw [pairDiagramValue_of_numCrossings_eq_zero _ _ _ _ _ _ rfl, c1, c2 (0 < n), c2 (n < 0),
    Fintype.prod_eq_single x fun y hy => absurd (hx y) hy, if_pos rfl]
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [h, not_lt.2 h.le, sign_neg h]
  · simp
  · simp [h, not_lt.2 h.le, sign_pos h]

/-- Example. The round circle with the integer `0` as a surgery component presents the manifold
`S¹ × S²`, with any orientation, together with the empty link: surgery on the unknot with framing
`0` gives `S¹ × S²`. -/
theorem isPairDiagram_circle_prod_sphere :
    ∀ (oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (o : circle.Orientation),
      WRT.IsPairDiagram circle o (fun _ => 0) (fun _ => true)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ := by
  intro oM o
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o
  obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere_zero oM
  refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩, T, e, g, hfr,
    ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
    fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
  simp [Skein.bandSet]

/-- Value. The odd case `p = r` of the formula at `r = 5` and a primitive tenth root of unity
`A`, where the Kirby colour is `ω'₅ = 1 + ⟨e_2⟩ e_2`, on the colours `0` and `2`: the constants
`η` and `κ` are not zero, `η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1` and `η² ⟨ω⟩_{U₀} = 1`, the brackets being
those of the unknots with framing `1`, `-1` and `0` coloured by the Kirby colour.  The colours
matter: on the colours `0, 1, 2, 3`, which the even case would take, the last number is `2`, and
on the colours `0, 1, 2` it is not `1`. -/
theorem eta_sq_mul_colouredStabilizer_five :
    ∀ A : ℂˣ, IsPrimitiveRoot (A : ℂ) 10 →
      WRT.eta 5 A ≠ 0 ∧ WRT.kappa 5 A ≠ 0 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours 5) 1 *
          WRT.colouredStabilizer A (WRT.levelColours 5) (-1) = 1 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours 5) 0 = 1 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (Finset.range 4) 0 = 2 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (Finset.range 3) 0 ≠ 1 := by
  intro A hA
  have hη := eta_values.1 5 A (by norm_num)
  have hs : ∀ ε : ℤ, WRT.colouredStabilizer A (WRT.levelColours 5) ε =
      1 + ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 - 1) ^ 2 *
        ((WRT.twistFactor A 2 ^ ε : ℂˣ) : ℂ) := by
    intro ε
    rw [levelColours_values.2.2.1, BracketSanity.colouredStabilizer_eq_sum,
      Finset.sum_pair (by norm_num), (BracketSanity.twistFactor_values ℂ A).1]
    simp [Chebyshev.S_two]
  have hS3 : Chebyshev.S ℂ 3 = X ^ 3 - 2 * X := by
    have h := Chebyshev.S_add_two ℂ 1
    norm_num at h
    rw [h, Chebyshev.S_two]
    ring
  have hs4 : WRT.colouredStabilizer A (Finset.range 4) 0 =
      1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 +
        ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 - 1) ^ 2 +
        ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 3 -
          2 * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ 2 := by
    rw [BracketSanity.colouredStabilizer_eq_sum]
    simp [Finset.sum_range_succ, Chebyshev.S_two, hS3]
  have hs3 : WRT.colouredStabilizer A (Finset.range 3) 0 =
      1 + (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 +
        ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 - 1) ^ 2 := by
    rw [BracketSanity.colouredStabilizer_eq_sum]
    simp [Finset.sum_range_succ, Chebyshev.S_two]
  have ht := BracketSanity.twistFactor_zpow ℂ A 2
  have hκ : WRT.kappa 5 A = WRT.eta 5 A * WRT.colouredStabilizer A (WRT.levelColours 5) 1 := rfl
  rw [hκ, hs 1, hs (-1), hs 0, hs4, hs3, ht.1, ht.2.1, ht.2.2]
  set a : ℂ := (A : ℂ) with ha
  set b : ℂ := ((A⁻¹ : ℂˣ) : ℂ) with hb
  have hab : a * b = 1 := by simp [ha, hb]
  have h10 : a ^ 10 = 1 := hA.pow_eq_one
  have h5 : a ^ 5 = -1 := by
    have h1 : a ^ 5 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h2 : (a ^ 5 - 1) * (a ^ 5 + 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · linear_combination h
  have h2 : a ^ 2 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hΦ : a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = 0 := by
    have h1 : a + 1 ≠ 0 := by
      intro h
      apply h2
      linear_combination (a - 1) * h
    apply mul_left_cancel₀ h1
    linear_combination h5
  have hbv : b = -a ^ 4 := by
    linear_combination b * h5 - a ^ 4 * hab
  set δ : ℂ := -a ^ 2 - b ^ 2 with hδ
  have hδ2 : δ ^ 2 = δ + 1 := by
    rw [hδ, hbv]
    linear_combination (-1 - a + a ^ 2 + a ^ 3 + a ^ 4 + 2 * a ^ 5 + a ^ 6 - a ^ 7 + a ^ 11 +
      a ^ 12) * hΦ
  have hq : (5 : ℂ) * WRT.eta 5 A ^ 2 = 3 - δ := by
    have h5c : ((5 : ℕ) : ℂ) = 5 := by norm_num
    rw [h5c] at hη
    linear_combination hη - hδ2 + 4 * (a * b + 1) * hab - (a ^ 2 + b ^ 2 - δ) * hδ
  have hu : a ^ 8 + b ^ 8 = -δ := by
    rw [hδ, hbv]
    linear_combination a ^ 2 * (a ^ 20 + a ^ 10 + 1) * h10
  have huv : a ^ 8 * b ^ 8 = 1 := by rw [← mul_pow, hab, one_pow]
  have hd : (δ ^ 2 - 1) ^ 2 = δ + 1 := by linear_combination (δ ^ 2 + δ) * hδ2
  have h50 : (5 : ℂ) ≠ 0 := by norm_num
  rw [hd]
  have h3 : WRT.eta 5 A ^ 2 * (1 + (δ + 1) * ((-1) ^ 2 * a ^ (2 * (2 + 2)))) *
      (1 + (δ + 1) * ((-1) ^ 2 * b ^ (2 * (2 + 2)))) = 1 := by
    apply mul_left_cancel₀ h50
    linear_combination (1 + (δ + 1) * a ^ 8) * (1 + (δ + 1) * b ^ 8) * hq - hδ2 +
      (3 - δ) * (δ + 1) * hu + (3 - δ) * (δ + 1) ^ 2 * huv
  have h0 : WRT.eta 5 A ^ 2 * (1 + (δ + 1) * 1) = 1 := by
    apply mul_left_cancel₀ h50
    linear_combination (δ + 2) * hq - hδ2
  refine ⟨fun h => ?_, fun h => ?_, h3, h0, ?_, fun h => ?_⟩
  · rw [h] at h0
    simp at h0
  · have : WRT.eta 5 A ^ 2 * (1 + (δ + 1) * ((-1) ^ 2 * a ^ (2 * (2 + 2)))) = 0 := by
      linear_combination WRT.eta 5 A * h
    rw [this, zero_mul] at h3
    exact zero_ne_one h3
  · apply mul_left_cancel₀ h50
    linear_combination (1 + δ ^ 2 + (δ + 1) + (δ ^ 3 - 2 * δ) ^ 2) * hq +
      (4 - 5 * δ - 5 * δ ^ 2 + 5 * δ ^ 3 + 2 * δ ^ 4 - δ ^ 5) * hδ2
  · have hδv : δ = -2 := by
      linear_combination 5 * h - (1 + δ ^ 2 + (δ + 1)) * hq - (1 - δ) * hδ2
    rw [hδv] at hδ2
    norm_num at hδ2

/-- Value. The odd case `p = r` of the formula, the invariant of the `SO(3)` theory, at `r = 5`
and a primitive tenth root of unity `A`.  The round circle with the integer `1` or `-1` as a
surgery component presents the 3-sphere with the empty link, and the formula on it,
`η² κ ^ (-ε) ⟨ω⟩_{U_ε}`, gives `η`, the value on the empty diagram.  The round circle with the
integer `0` presents `S¹ × S²` with the empty link, and the formula on it, `η² ⟨ω⟩_{U₀}`, gives
`1`: the pair has the value `1`.  The colours of the Kirby colour matter here: on the colours
`0, 1, 2` the number `η² ⟨ω⟩_{U₀}` is not `1`. -/
theorem isPairValue_five :
    ∀ (A : ℂˣ), IsPrimitiveRoot (A : ℂ) 10 → ∀ o : circle.Orientation,
      (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        WRT.IsPairValue 5 A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) ∅
            (WRT.pairDiagramValue 5 A circle o (fun _ => ε) fun _ => true) ∧
          WRT.pairDiagramValue 5 A circle o (fun _ => ε) (fun _ => true) = WRT.eta 5 A) ∧
        (∀ oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
          (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          WRT.IsPairValue 5 A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ 1) ∧
        WRT.pairDiagramValue 5 A circle o (fun _ => 0) (fun _ => true) =
          WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours 5) 0 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours 5) 0 = 1 ∧
        WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (Finset.range 3) 0 ≠ 1 := by
  intro A hA o
  obtain ⟨hη, hκ, hkey, hzero, -, hne⟩ := eta_sq_mul_colouredStabilizer_five A hA
  have hκ' : WRT.kappa 5 A = WRT.eta 5 A * WRT.colouredStabilizer A (WRT.levelColours 5) 1 := rfl
  have hs : WRT.colouredStabilizer A (WRT.levelColours 5) 1 ≠ 0 := by
    intro h0
    rw [hκ', h0, mul_zero] at hκ
    exact hκ rfl
  have hform : WRT.pairDiagramValue 5 A circle o (fun _ => 0) (fun _ => true) =
      WRT.eta 5 A ^ 2 * WRT.colouredStabilizer A (WRT.levelColours 5) 0 := by
    rw [pairDiagramValue_circle]
    simp
  refine ⟨fun ε hε => ⟨⟨circle, o, fun _ => ε, fun _ => true,
    (isPairDiagram_sphere_circle ε o hε).1, rfl⟩, ?_⟩, fun oM => ⟨circle, o, fun _ => 0,
    fun _ => true, isPairDiagram_circle_prod_sphere oM o, by rw [hform, hzero]⟩, hform, hzero,
    hne⟩
  rw [pairDiagramValue_circle]
  rcases hε with rfl | rfl
  · rw [sign_pos one_pos, SignType.coe_one, hκ']
    simp only [zpow_neg, zpow_one]
    field_simp
  · rw [sign_neg (by norm_num), SignType.coe_neg_one, hκ']
    simp only [neg_neg, zpow_one]
    linear_combination WRT.eta 5 A * hkey

/-- Value. The odd case `p = r` of the formula at every odd `r ≥ 3` and `A = exp(iπ/r)`, a
primitive `2r`-th root of unity.  The round circle with the integer `1` or `-1` as a surgery
component presents the 3-sphere with the empty link, and the formula on it,
`η² κ ^ (-ε) ⟨ω⟩_{U_ε}`, gives `η`, the value on the empty diagram; the round circle with the
integer `0` presents `S¹ × S²` with the empty link, and the formula on it, `η² ⟨ω⟩_{U₀}`, gives
`1`: the pair has the value `1`. -/
theorem isPairValue_odd :
    ∀ p : ℕ, Odd p → 3 ≤ p → ∀ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi * Complex.I / p) →
      ∀ o : circle.Orientation,
        (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
          WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
              (Manifold.sphereOrientation 3) ∅
              (WRT.pairDiagramValue p A circle o (fun _ => ε) fun _ => true) ∧
            WRT.pairDiagramValue p A circle o (fun _ => ε) (fun _ => true) = WRT.eta p A) ∧
          ∀ oM : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
            (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
            WRT.IsPairValue p A (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) oM ∅ 1 := by
  intro p hp h3 A hA o
  refine ⟨fun ε hε => ⟨⟨circle, o, fun _ => ε, fun _ => true,
    (isPairDiagram_sphere_circle ε o hε).1, rfl⟩, ?_⟩, fun oM => ⟨circle, o, fun _ => 0,
    fun _ => true, isPairDiagram_circle_prod_sphere oM o, ?_⟩⟩
  · have h := WRT.eta_sq_mul_kappa_zpow_mul_colouredStabilizer_of_coe_eq hp h3 A hA hε
    rw [pairDiagramValue_circle]
    rcases hε with rfl | rfl
    · rwa [sign_pos one_pos, SignType.coe_one]
    · rwa [sign_neg (by norm_num), SignType.coe_neg_one]
  · rw [pairDiagramValue_circle, ← WRT.eta_sq_mul_colouredStabilizer_zero_of_coe_eq hp h3 A hA]
    simp

/-- Property. The link of a pair is empty exactly when all components of the diagram are surgery
components: every component of the link is drawn by a component of the diagram that is not coloured
by the Kirby colour. -/
theorem eq_empty_iff_of_isPairDiagram :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (D : PD)
      (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
      WRT.IsPairDiagram D o f c M oM Λ → ((Λ : Set M) = ∅ ↔ ∀ a, c a = true) := by
  rintro E _ _ H _ I M _ _ _ oM Λ D o f c ⟨k, l, L, T, e, g, -, hvia, hc, -, hΛ⟩
  rw [hΛ]
  constructor
  · intro h
    obtain rfl : l = 0 := by
      by_contra hl
      exact (Set.eq_empty_iff_forall_notMem.1 h _)
        (Set.mem_image_of_mem g ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩)
    exact fun a => (hc a).2 ⟨e a, rfl⟩
  · intro h
    obtain rfl : l = 0 := by
      by_contra hl
      obtain ⟨a, ha⟩ := hvia.1.2 (Fin.natAdd k ⟨0, Nat.pos_of_ne_zero hl⟩)
      obtain ⟨i, hi⟩ := (hc a).1 (h a)
      have := congrArg Fin.val (ha.symm.trans hi)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [Skein.bandSet]

/-- Property (Remark 2.2 (3)). `⟨S³, L⟩ = η ⟨L⟩` for any link `L`: a pair presented by a framed
link diagram `(D, f)` without surgery components, so that the manifold is the 3-sphere, has the
value `η` times the Kauffman bracket of the framed link, which is the Kauffman state sum of `D`
times `(-A³) ^ (f a - w a)` for every component `a` with writhe `w a`; this holds for every `p`
and every unit `A`. -/
theorem isPairValue_of_isPairDiagram_false :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (p : ℕ)
      (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      WRT.IsPairDiagram D o f (fun _ => false) M oM Λ →
        WRT.IsPairValue p A M oM Λ
          (WRT.eta p A * ((∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
            LinkPoly.bracketAt A D)) := by
  intro E _ _ H _ I M _ _ _ oM Λ p A D o f h
  refine ⟨D, o, f, fun _ => false, h, ?_⟩
  have hc : IsEmpty {a : D.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  have hcard : Fintype.card {a : D.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero
  have hsig : (((WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a : D.Component // (fun _ => false) a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    unfold Matrix.signature Matrix.posInertia Matrix.negInertia
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    simp
  have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
  unfold WRT.pairDiagramValue
  rw [hcard, hsig, ← LinkPoly.multiBracketAt_C_mul_X, h1]
  simp

/-- Value. On a diagram all of whose components are link components the formula gives `η` times
the Kauffman state sum of the diagram times `(-A³) ^ (f a - w a)` for every component `a`, where
`w a` is the writhe of `a`. -/
theorem pairDiagramValue_of_forall_false :
    ∀ (p : ℕ) (A : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      WRT.pairDiagramValue p A D o f (fun _ => false) =
        WRT.eta p A * ((∏ a, (((-A ^ 3) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
          LinkPoly.bracketAt A D) := by
  intro p A D o f
  have hc : IsEmpty {a : D.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  have hcard : Fintype.card {a : D.Component // (fun _ => false) a = true} = 0 :=
    Fintype.card_eq_zero
  have hsig : (((WRT.framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a : D.Component // (fun _ => false) a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    unfold Matrix.signature Matrix.posInertia Matrix.negInertia
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    simp
  have h1 : WRT.twistFactor A 1 = -A ^ 3 := by simp [WRT.twistFactor]
  unfold WRT.pairDiagramValue
  rw [hcard, hsig, ← LinkPoly.multiBracketAt_C_mul_X, h1]
  simp

/-- Value with a crossing. On the circle with one positive kink, of writhe `1`, carrying the
integer `n` as a link component, the formula gives `η (-A³) ^ n (-A² - A⁻²)`, the number that it
gives on the round circle with the integer `n`: the kink is counted once, in the state sum, and
taken off again by the exponent `n - 1`. -/
theorem pairDiagramValue_kinkCode :
    ∀ (p : ℕ) (A : ℂˣ) (n : ℤ),
      WRT.pairDiagramValue p A (kinkCode 0) (kinkOrientation 0) (fun _ => n) (fun _ => false) =
        WRT.eta p A * ((((-A ^ 3) ^ n : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  intro p A n
  have hcard : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  have hlink : (kinkCode 0).linking (kinkOrientation 0) x x = 1 := by
    unfold PD.linking
    rw [Finset.sum_filter, Fin.sum_univ_one, if_pos ⟨(hx _), (hx _)⟩]
    exact sign_kinkCode 0
  rw [pairDiagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy,
    hlink, LinkPoly.bracketAt_kinkCode_zero]
  have h3 : (((-A ^ 3) ^ n : ℂˣ) : ℂ) = (((-A ^ 3) ^ (n - 1) : ℂˣ) : ℂ) * (-(A : ℂ) ^ 3) := by
    rw [show (-(A : ℂ) ^ 3) = (((-A ^ 3 : ℂˣ)) : ℂ) by simp, ← Units.val_mul, ← zpow_add_one,
      sub_add_cancel]
  rw [h3]
  ring

/-- Example with a crossing. The pair of the 3-sphere and the annulus around an unknot whose edge
links the core `n` times is presented by the round circle with the integer `n` and also by the
circle with one positive kink, of writhe `1`, with the same integer `n`; the number that the
formula gives on the kinked diagram is a value of the pair, and it is `η (-A³) ^ n (-A² - A⁻²)`,
the value computed on the round circle: the kink enters the state sum with the factor `-A³` and
is taken off by the exponent `n - 1`. -/
theorem isPairValue_sphere_kinkCode :
    ∀ (n : ℤ) (o : circle.Orientation),
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          WRT.IsPairDiagram (kinkCode 0) (kinkOrientation 0) (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          ∀ (p : ℕ) (A : ℂˣ),
            WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
                (Manifold.sphereOrientation 3) Λ
                (WRT.pairDiagramValue p A (kinkCode 0) (kinkOrientation 0) (fun _ => n)
                  fun _ => false) ∧
              WRT.pairDiagramValue p A (kinkCode 0) (kinkOrientation 0) (fun _ => n)
                  (fun _ => false) =
                WRT.eta p A *
                  ((((-A ^ 3) ^ n : ℂˣ) : ℂ) * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  intro n o
  have key : ∀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K₁ = Knot.SphereTube.greatCircle →
        ∃ T : Knot.Tube K₁, ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = n := by
    rintro K₁ rfl
    exact ⟨Knot.SphereTube.tube n, fun i => by
      rw [Fin.fin_one_eq_zero i]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube n⟩
  obtain ⟨T, hT⟩ := key _ Kirby.greatCircle_eq_unlink_one_toSphere.symm
  obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    FramedDiagramSanity.isFramedDiagramOfSphere_unknot n o
  obtain ⟨K', P', comp', par', e', h1', h2', h3', h4', h5'⟩ :=
    (FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff.2.2 n n).2 rfl
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hdiag : WRT.IsPairDiagram (kinkCode 0) (kinkOrientation 0) (fun _ => n) (fun _ => false)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := 1))) :=
    ⟨0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => n⟩, T, e', id, hT,
      ⟨e'.bijective, K', P', comp', par', h1', h2', h3', h4', h5'⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩
  exact ⟨T.band (Fin.natAddEmb 0 (m := 1)),
    ⟨0, 1, ⟨(Knot.unlink 1).toSphere, fun _ => n⟩, T, e, id, hT,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩,
    hdiag, fun p A => ⟨⟨_, _, _, _, hdiag, rfl⟩, pairDiagramValue_kinkCode p A n⟩⟩

/-- Property. Let `(P, o)` be a diagram of a knot in the 3-sphere.  With the band of any tube
around the knot, the pair of the sphere and the band has, for every `p` and every unit `A`, the
value `η (-A³) ^ (a - w) ⟨P⟩`, where `a` is the linking number of the knot with the parallel of
the band, `w` is the writhe of the diagram and `⟨P⟩` is its Kauffman state sum: `η` times the
Kauffman bracket of the knot with the framing `a`. -/
theorem isPairValue_sphere_knot :
    ∀ (P : PD) (o : P.Orientation)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      P.IsDiagramOfSphere o K → ∀ (T : Knot.Tube K) (p : ℕ) (A : ℂˣ),
        WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) (T.band (Fin.natAddEmb 0 (m := 1)))
          (WRT.eta p A *
            ((((-A ^ 3) ^ ((T.corePair 0).sphereLinkingNumber 0 1 - P.writhe o) : ℂˣ) : ℂ) *
              LinkPoly.bracketAt A P)) := by
  intro P o K hP T p A
  obtain ⟨K', D, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    hP.isFramedDiagramOfSphere_knot ((T.corePair 0).sphereLinkingNumber 0 1)
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (WRT.attachingMaps fun i : Fin 0 => T (Fin.castAdd 1 i))
  have hcard : Fintype.card P.Component = 1 := hP.card_component
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hcard
  refine ⟨P, o, fun _ => (T.corePair 0).sphereLinkingNumber 0 1, fun _ => false,
    ⟨0, 1, ⟨K, fun _ => (T.corePair 0).sphereLinkingNumber 0 1⟩, T, e, id,
      fun i => by rw [Fin.fin_one_eq_zero i],
      ⟨e.bijective, K', D, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun hc => Bool.noConfusion hc, fun hi => hi.choose.elim0⟩,
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
      (Set.image_id _).symm⟩, ?_⟩
  have hlink : P.linking o x x = P.writhe o := by
    unfold PD.linking PD.writhe
    rw [Finset.filter_true_of_mem]
    intro c _
    exact ⟨hx _, hx _⟩
  rw [pairDiagramValue_of_forall_false, Fintype.prod_eq_single x fun y hy => absurd (hx y) hy,
    hlink]

/-- Example, a chiral pair. The left-handed and the right-handed trefoil in the 3-sphere have
tubes.  With the band of any tube around the left-handed trefoil the pair of the sphere and the
band has the value `η (-A³) ^ (a + 3) (-A² - A⁻²) (A⁷ - A³ - A⁻⁵)`, and with the band of any
tube around the right-handed trefoil it has the value
`η (-A³) ^ (a - 3) (-A² - A⁻²) (A⁻⁷ - A⁻³ - A⁵)`, where `a` is the linking number of the knot
with the parallel of the band: the standard diagram of the left-handed trefoil, with three
negative crossings, has the Kauffman bracket `(-A² - A⁻²) (A⁷ - A³ - A⁻⁵)`, and its mirror
image, with three positive crossings, has the bracket with `A` and `A⁻¹` exchanged. -/
theorem isPairValue_sphere_trefoil :
    Nonempty (Knot.Tube Knot.leftTrefoil.toSphere) ∧
      Nonempty (Knot.Tube Knot.rightTrefoil.toSphere) ∧
      (∀ (T : Knot.Tube Knot.leftTrefoil.toSphere) (p : ℕ) (A : ℂˣ),
        WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) (T.band (Fin.natAddEmb 0 (m := 1)))
          (WRT.eta p A *
            ((((-A ^ 3) ^ ((T.corePair 0).sphereLinkingNumber 0 1 + 3) : ℂˣ) : ℂ) *
              ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
                ((A : ℂ) ^ 7 - (A : ℂ) ^ 3 - ((A⁻¹ : ℂˣ) : ℂ) ^ 5))))) ∧
      ∀ (T : Knot.Tube Knot.rightTrefoil.toSphere) (p : ℕ) (A : ℂˣ),
        WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) (T.band (Fin.natAddEmb 0 (m := 1)))
          (WRT.eta p A *
            ((((-A ^ 3) ^ ((T.corePair 0).sphereLinkingNumber 0 1 - 3) : ℂˣ) : ℂ) *
              ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
                (((A⁻¹ : ℂˣ) : ℂ) ^ 7 - ((A⁻¹ : ℂˣ) : ℂ) ^ 3 - (A : ℂ) ^ 5)))) := by
  have hb : ∀ A : ℂˣ, LinkPoly.bracketAt A (Example.trefoilCode true) =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
        ((A : ℂ) ^ 7 - (A : ℂ) ^ 3 - ((A⁻¹ : ℂˣ) : ℂ) ^ 5) := by
    intro A
    have hxy : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    have hn : (Example.trefoilCode true).numCrossings = 3 := rfl
    have hp : LinkPoly.stateProfile (Example.trefoilCode true) =
        {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} :=
      PD.trefoilCode_profile
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hp, hn]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    linear_combination (3 * (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) ^ 4 - (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 5 +
      4 * (A : ℂ) ^ 3 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 - 3 * (A : ℂ) ^ 4 * ((A⁻¹ : ℂˣ) : ℂ) ^ 3 +
      (A : ℂ) ^ 5 - 2 * (A : ℂ) ^ 6 * ((A⁻¹ : ℂˣ) : ℂ)) * hxy
  refine ⟨Knot.Tube.nonempty_sphere _, Knot.Tube.nonempty_sphere _, fun T p A => ?_,
    fun T p A => ?_⟩
  · have h := isPairValue_sphere_knot _ _ _ PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere T p A
    rw [Example.writhe_trefoilCode.1, sub_neg_eq_add, hb] at h
    exact h
  · have h := isPairValue_sphere_knot _ _ _
      PD.isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere T p A
    rw [PD.mirror_writhe _ (Example.trefoilCodeOrientation true) _ rfl,
      Example.writhe_trefoilCode.1, LinkPoly.bracketAt_mirror, hb, inv_inv] at h
    have e : (-((A⁻¹ : ℂˣ) : ℂ) ^ 2 - (A : ℂ) ^ 2) = (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
      ring
    rw [e] at h
    exact h

/-- Non-example: the orientation counts.  For every `n ≠ 0` the 3-sphere contains a framed link,
an annulus around an unknot whose edge links the core `n` times, which the round circle with the
integer `n` presents with the standard orientation of the sphere and does not present with the
opposite one. -/
theorem not_isPairDiagram_sphere_neg_orientation :
    ∀ (n : ℤ) (o : circle.Orientation), n ≠ 0 →
      ∃ Λ : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ ∧
          (∀ (p : ℕ) (A : ℂˣ),
            WRT.IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
              (Manifold.sphereOrientation 3) Λ
              (WRT.pairDiagramValue p A circle o (fun _ => n) fun _ => false)) ∧
          ¬ WRT.IsPairDiagram circle o (fun _ => n) (fun _ => false)
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (-Manifold.sphereOrientation 3) Λ := by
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
  refine ⟨_, hdiag, fun p A => ⟨circle, o, _, _, hdiag, rfl⟩, fun hD => ?_⟩
  have hemb : (Fin.natAddEmb 0 (m := 1) : Fin 1 ↪ Fin 1) = Function.Embedding.refl _ := by
    ext i
    simp
  have hcard : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  obtain ⟨x, -⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [hemb] at hD
  have hx := hD.eq_neg_sphereLinkingNumber T hcard (Relation.EqvGen.refl _) x
  rw [hT] at hx
  omega

/-- Example with a surgery component that has a crossing. The circle with one positive kink and
the integer `1` or `-1`, as a surgery component, also presents the 3-sphere with the empty link,
and at `p = 2r` and a primitive `4r`-th root of unity the formula gives `η` on it: the Kirby
colour is twisted `ε - 1` times, which takes off the kink. -/
theorem isPairValue_sphere_kink_surgery :
    ∀ (ε : ℤ), ε = 1 ∨ ε = -1 → ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
      WRT.IsPairValue (2 * r) A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) ∅
          (WRT.pairDiagramValue (2 * r) A (kinkCode 0) (kinkOrientation 0) (fun _ => ε)
            fun _ => true) ∧
        WRT.pairDiagramValue (2 * r) A (kinkCode 0) (kinkOrientation 0) (fun _ => ε)
          (fun _ => true) = WRT.eta (2 * r) A := by
  intro ε hε r A hr hA
  let o : circle.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => false⟩
  obtain ⟨-, hval⟩ := isPairDiagram_sphere_circle ε o hε
  have hk := (FramedDiagramSanity.isFramedDiagramOfSphere_kinkCode_iff.2.2 ε ε).2 rfl
  have hc := FramedDiagramSanity.isFramedDiagramOfSphere_unknot ε o
  refine ⟨⟨_, _, _, _, ?_, rfl⟩, (?_ : _ = _).trans (hval r A hr hA)⟩
  · obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := hk
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := Kirby.isSurgery_unlink_one_toSphere hε
    refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => ε⟩, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]
  have hsum := (WRT.isLinkSum_of_isFramedDiagramOfSphere (A := A) hk hr).eq
    (WRT.isLinkSum_of_isFramedDiagramOfSphere (A := A) hc hr)
  have h1 : Fintype.card circle.Component = 1 :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  have h2 : Fintype.card (kinkCode 0).Component = 1 := by
    rw [PD.card_component]
    decide
  have : Subsingleton circle.Component := Fintype.card_le_one_iff_subsingleton.1 h1.le
  let u := (Fintype.equivOfCardEq (h1.trans h2.symm)).subtypeEquiv
    (p := fun _ => true = true) (q := fun _ => true = true) fun _ => Iff.rfl
  have hsig : (((WRT.framedLinkingMatrix (kinkCode 0) (kinkOrientation 0) fun _ => ε).submatrix
        (Subtype.val : {a // (fun _ => true) a = true} → _) Subtype.val).map
          (Int.cast : ℤ → ℝ)).signature =
      (((WRT.framedLinkingMatrix circle o fun _ => ε).submatrix
        (Subtype.val : {a // (fun _ => true) a = true} → _) Subtype.val).map
          (Int.cast : ℤ → ℝ)).signature := by
    rw [← Matrix.signature_reindex u]
    congr 1
    have : Subsingleton (kinkCode 0).Component := Fintype.card_le_one_iff_subsingleton.1 h2.le
    ext a b
    obtain rfl := Subsingleton.elim a b
    simp [WRT.framedLinkingMatrix]
  unfold WRT.pairDiagramValue
  rw [hsig, Fintype.card_congr u.symm]
  congr 1
  simp only [levelColours_values.1 r, if_true]
  exact hsum

end WRT.PairSanity
