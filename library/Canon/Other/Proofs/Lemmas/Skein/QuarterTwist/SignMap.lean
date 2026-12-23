import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Components
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Parity
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Transfer
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# From the skein algebra at `A` to that at `i A`

Given the multicurve bases at `A` and at `B = i A`, where `i² = -1`, the linear map that changes
the sign of a multicurve by the number of its components does so for every crossingless diagram,
as `-B² - B⁻²` is the negative of `-A² - A⁻²`. So it sends a chord diagram with an offset to `i`
to its corrected degree times the diagram at `B`, up to the sign of the number of chords.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : ManifoldOrientation I F) {R : Type*} [CommRing R] {A B : Rˣ} {i : R}

/-- The bases of multicurves give the linear map with the sign of the number of components. -/
theorem exists_signMap (b : Basis (Multicurve I F) R (SkeinAlgebra o R A))
    (hb : ∀ P, b (Multicurve.mk P) = SkeinAlgebra.mk o R A P.flatLift) :
    ∃ Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B, ∀ P : SimpleDiagram I F,
      Θ (SkeinAlgebra.mk o R A P.flatLift) =
        (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift := by
  let v : Multicurve I F → SkeinAlgebra o R B :=
    Quot.lift (fun P => (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift) fun P Q h =>
        by
      rw [SimpleDiagram.IsIsotopic.numComponents_eq h,
        SkeinAlgebra.mk_eq_of_isIsotopic o R B (SimpleDiagram.IsIsotopic.flatLift h)]
  exact ⟨b.constr R v, fun P => by rw [← hb, Basis.constr_basis]; rfl⟩

variable {o}

omit [T2Space F] in
/-- Disjoint curves are the flat lift of the simple diagram of those that bound no disc, times
`-A² - A⁻²` for each of the others. -/
lemma exists_prod_flatLift_eq (cs : List (SimpleClosedCurve I F))
    (hd : cs.Pairwise fun γ δ => Disjoint γ.range δ.range) :
    ∃ (t : ℕ) (P : SimpleDiagram I F), cs.length = P.numComponents + t ∧
      ∀ (S : Type*) [CommRing S] (C : Sˣ), (∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
        SkeinAlgebra.mk o S C γ.flatLift = -((C : S) ^ 2 + (↑C⁻¹ : S) ^ 2) • 1) →
        (cs.map fun γ => SkeinAlgebra.mk o S C γ.flatLift).prod =
          (-((C : S) ^ 2 + (↑C⁻¹ : S) ^ 2)) ^ t • SkeinAlgebra.mk o S C P.flatLift := by
  classical
  set p : SimpleClosedCurve I F → Bool := fun γ => decide ¬γ.BoundsDisc with hp
  set keep := cs.filter p with hk
  have hkd : keep.Pairwise fun γ δ => Disjoint γ.range δ.range := hd.filter p
  let P : SimpleDiagram I F :=
    { numComponents := keep.length
      component := fun j => keep[j]
      disjoint := fun a b hab => by
        rcases lt_or_gt_of_ne hab with h | h
        · exact List.pairwise_iff_getElem.1 hkd a b a.2 b.2 h
        · exact (List.pairwise_iff_getElem.1 hkd b a b.2 a.2 h).symm
      not_boundsDisc := fun j => by
        have h : keep[(j : ℕ)] ∈ cs.filter p := List.getElem_mem j.2
        simpa [hp] using (List.mem_filter.1 h).2 }
  refine ⟨cs.countP fun γ => decide γ.BoundsDisc, P, ?_, fun S _ C hC => ?_⟩
  · show cs.length = keep.length + _
    rw [hk, ← List.countP_eq_length_filter, List.length_eq_countP_add_countP p]
    congr 1
    exact List.countP_congr fun γ _ => by simp [hp]
  · have hPf : SkeinAlgebra.mk o S C P.flatLift =
        (keep.map fun γ => SkeinAlgebra.mk o S C γ.flatLift).prod := by
      rw [P.mk_flatLift_eq_prod o S C]
      congr 1
      exact List.ext_getElem (by simp [P]) fun j _ _ => by simp [P]
    rw [hPf, hk]
    clear hk hkd hd hPf P keep
    induction cs with
    | nil => simp
    | cons γ cs ih =>
      rw [List.map_cons, List.prod_cons, ih, List.filter_cons, List.countP_cons]
      by_cases hγ : γ.BoundsDisc
      · rw [hC γ hγ]
        simp [hp, hγ, pow_succ, smul_smul]
      · simp [hp, hγ]

omit [T2Space F] in
/-- The sign map on a vertically framed link with an embedded shadow. -/
theorem signMap_mk (hi : i * i = -1) (hB : (B : R) = i * A)
    {Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B}
    (hΘ : ∀ P : SimpleDiagram I F, Θ (SkeinAlgebra.mk o R A P.flatLift) =
      (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift)
    (hdA : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R A γ.flatLift = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1)
    (hdB : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R B γ.flatLift = -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2) • 1)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hinj : ∀ a b s t, (L.curve a s).1 = (L.curve b t).1 → a = b ∧ ∃ m : ℤ, t = s + m) :
    Θ (SkeinAlgebra.mk o R A L) = (-1 : R) ^ L.numComponents • SkeinAlgebra.mk o R B L := by
  obtain ⟨c, hc, hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed hL hinj
  obtain ⟨t, P, hlen, hprod⟩ := exists_prod_flatLift_eq (o := o) (List.ofFn c)
    (List.pairwise_ofFn.2 fun _ _ h => hd h.ne)
  have hneg : -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2) = -(-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
    have hinv : (↑B⁻¹ : R) = -(i * (↑A⁻¹ : R)) :=
      (Units.inv_eq_of_mul_eq_one_right (by
        rw [hB, mul_neg, mul_mul_mul_comm, hi, Units.mul_inv, neg_one_mul, neg_neg]))
    rw [hinv, hB, neg_sq, mul_pow, mul_pow, pow_two i, hi]
    ring
  have hA := hprod R A hdA
  have hB' := hprod R B hdB
  rw [List.map_ofFn] at hA hB'
  have hn : (-1 : R) ^ L.numComponents = (-1 : R) ^ (P.numComponents + t) :=
    congrArg _ (by simpa using hlen)
  rw [SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R A hL c hc hd,
    SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R B hL c hc hd,
    hn,
    show (fun a => SkeinAlgebra.mk o R A (c a).flatLift) =
      (fun γ => SkeinAlgebra.mk o R A γ.flatLift) ∘ c from rfl, hA,
    show (fun a => SkeinAlgebra.mk o R B (c a).flatLift) =
      (fun γ => SkeinAlgebra.mk o R B γ.flatLift) ∘ c from rfl, hB', hneg,
    map_smul, hΘ, smul_smul, smul_smul, neg_pow (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) t, pow_add]
  congr 1
  rw [show (-1 : R) ^ P.numComponents * (-1) ^ t *
      ((-1) ^ t * (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ t)
    = ((-1 : R) ^ t * (-1) ^ t) * ((-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ t * (-1) ^ P.numComponents)
        by
    ring, ← pow_add, Even.neg_one_pow ⟨t, rfl⟩, one_mul]

namespace BandModel

open BandData ChordCalculus

variable {G : BandData F} {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {c : ℕ → ZMod 2}

/-- The sign map on a crossingless chord diagram with an offset. -/
theorem signMap_diagramSkein (hi : i * i = -1) (hB : (B : R) = i * A) (hG : IsBandGraph o G)
    {j : R} (hj : j * j = -1)
    {Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B}
    (hΘ : ∀ P : SimpleDiagram I F, Θ (SkeinAlgebra.mk o R A P.flatLift) =
      (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift)
    (hdA : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R A γ.flatLift = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1)
    (hdB : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R B γ.flatLift = -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2) • 1)
    (hl : IsState G.sideDisc l) (hc : IsCrossingless G.sidePos l)
    (hoff : IsOffset G.sidePos G.sideDisc c (ends l)) :
    Θ (diagramSkein o R A G l) =
      ((-1 : R) ^ l.length * j ^ (offsetDegree G.sidePos G.sideDisc c l).val) •
        diagramSkein o R B G l := by
  classical
  have hpos := hG.sidePos_injective
  have hmono : ∀ s t, G.sidePos s ≤ G.sidePos t → G.sideDisc s ≤ G.sideDisc t :=
    fun _ _ => G.sideDisc_mono
  set S : Set (Port (Fin G.numEdges)) :=
    {p | p ∈ ends l ∧ portParity G.sidePos G.sideDisc c (ends l) p = 0}
  have hpm := fun {p} (hp : p ∈ ends l) => hl.portParity_mate hpos hc c hp
  have hSp : ∀ p ∈ S, partner (mate l p) ∈ S := fun p ⟨hp, h0⟩ => by
    have hm := (hl.mate_spec hp).1
    refine ⟨hl.partner_mem _ hm, ?_⟩
    have := hoff.mem _ hm
    rwa [hpm hp, h0, zero_add, add_eq_left] at this
  have hSm : ∀ p ∈ ends l, p ∈ S ↔ mate l p ∉ S := fun p hp => by
    simp only [S, Set.mem_ofPred_eq, hp, (hl.mate_spec hp).1, true_and, hpm hp]
    generalize portParity G.sidePos G.sideDisc c (ends l) p = u
    revert u
    decide
  have : Finite S := ((List.finite_toSet (ends l)).subset fun p hp => hp.1).to_subtype
  let f : Equiv.Perm S := Equiv.ofBijective (fun p => ⟨partner (mate l p), hSp p p.2⟩)
    (Finite.injective_iff_bijective.1 fun p q h => Subtype.ext (by
      have h' := congrArg (fun x : S => mate l (partner x.1)) h
      simpa [partner_partner, (hl.mate_spec p.2.1).2.1, (hl.mate_spec q.2.1).2.1] using h'))
  have hΛ := hG.isAdmissible_rankLayout hl
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛ
  have hn : L.numComponents = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) :=
    numComponents_eq_card_starts hG hΛ hl hL (fun p hp => hp.1) hSm f fun _ => rfl
  have hdeg : offsetDegree G.sidePos G.sideDisc c l = doubleParity
      ((l.length + L.numComponents : ℕ) : ZMod 2) := by
    rw [hl.offsetDegree_eq hpos hmono hc hoff (f : Equiv.Perm {p // p ∈ ends l ∧
      portParity G.sidePos G.sideDisc c (ends l) p = 0}) fun _ => rfl, hn]
  have hpow : ∀ N : ℕ, j ^ (doubleParity (N : ZMod 2)).val = (-1 : R) ^ N := fun N => by
    have h4 : j ^ 4 = 1 := by rw [pow_succ, pow_succ, pow_two, hj]; simp [hj]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_succ, map_add, pow_val_add h4, ih, pow_succ,
        show (doubleParity 1).val = 2 from rfl, pow_two, hj]
  rw [diagramSkein_eq o R A hG hl hΛ hL, diagramSkein_eq o R B hG hl hΛ hL,
    signMap_mk hi hB hΘ hdA hdB (hΛ.isVerticallyFramed hL)
      (injective_projection_of_isCrossingless hG hΛ hl hL hc),
    hdeg, hpow, ← pow_add, show l.length + (l.length + L.numComponents) =
      2 * l.length + L.numComponents by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The sign map on every chord diagram with an offset. -/
theorem signMap_diagramSkein_eq (hi : i * i = -1) (hB : (B : R) = i * A) (hG : IsBandGraph o G)
    {Θ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R B}
    (hΘ : ∀ P : SimpleDiagram I F, Θ (SkeinAlgebra.mk o R A P.flatLift) =
      (-1 : R) ^ P.numComponents • SkeinAlgebra.mk o R B P.flatLift)
    (hdA : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R A γ.flatLift = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1)
    (hdB : ∀ γ : SimpleClosedCurve I F, γ.BoundsDisc →
      SkeinAlgebra.mk o R B γ.flatLift = -((B : R) ^ 2 + (↑B⁻¹ : R) ^ 2) • 1)
    (hvA : IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o R A G))
    (hvB : IsKauffmanValue G.sidePos G.sideDisc B⁻¹ (diagramSkein o R B G))
    (hl : IsState G.sideDisc l) (hoff : IsOffset G.sidePos G.sideDisc c (ends l)) :
    Θ (diagramSkein o R A G l) =
      ((-1 : R) ^ l.length * (-i) ^ (offsetDegree G.sidePos G.sideDisc c l).val) •
        diagramSkein o R B G l := by
  have hsq : (-1 : R) ^ l.length * (-1) ^ l.length = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨l.length, rfl⟩]
  have hi' : -i * -i = -1 := by rw [neg_mul_neg, hi]
  have hB' : ((B⁻¹ : Rˣ) : R) = -i * ((A⁻¹ : Rˣ) : R) := Units.inv_eq_of_mul_eq_one_right (by
    rw [hB, neg_mul, mul_neg, mul_mul_mul_comm, hi, Units.mul_inv, neg_one_mul, neg_neg])
  have h := map_val_eq (Θ := (-1 : R) ^ l.length • Θ) (χ := c) (S := ends l) hG.sidePos_injective
    (fun _ _ => G.sideDisc_mono) hi' hB' hvA hvB (fun m hm hp hmc => ?_) hl (List.Perm.refl _)
  · rw [LinearMap.smul_apply] at h
    rw [mul_smul, ← h, smul_smul, hsq, one_smul]
  · have hoff' : IsOffset G.sidePos G.sideDisc c (ends m) := by
      have e : ∀ a, portParity G.sidePos G.sideDisc c (ends m) a =
          portParity G.sidePos G.sideDisc c (ends l) a := fun a => by
        simp only [portParity, numBelow_perm (hp.map _)]
      exact ⟨fun a ha => by rw [e, e]; exact hoff.mem a (hp.mem_iff.1 ha),
        fun a ha => by rw [e, e]; exact hoff.notMem a fun h' => ha (hp.mem_iff.2 h')⟩
    have hlen : m.length = l.length := by
      have := hp.length_eq
      rw [length_ends, length_ends] at this
      omega
    rw [LinearMap.smul_apply, signMap_diagramSkein hi hB hG hi' hΘ hdA hdB hm hmc hoff', smul_smul,
      hlen, ← mul_assoc, hsq, one_mul]

end BandModel

end Canon.Skein

end
