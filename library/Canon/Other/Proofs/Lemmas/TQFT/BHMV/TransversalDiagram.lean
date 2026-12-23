import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatResolution
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic

/-!
# Flat diagrams transversal to a pants decomposition

The flat links of a collar of a handlebody whose shadows cross the curves of a diagram
transversally are graded by their numbers of crossings with the curves and by the signs of their
windings round the holes.

## Main definitions

* `Canon.collarVector`: the vector of a link of a collar;
* `Canon.collarSigns`: its winding signs round the holes;
* `Canon.FramedLink.IsTransverseFlat`, `Canon.crossingNumbers`;
* `Canon.crossingSpan`: the span of the vectors with given crossing numbers and signs;
* `Canon.FramedLink.IsStraightAt`: straight strands in a band.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open BHMVPlanar (Hole holeAngle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The vector in the state space of a skein of a collar. -/
def collarVector :
    SkeinModule (Skein.thickeningOrientation o) R A →ₗ[R] bhmvStateSpace R A genera :=
  (Submodule.mkQ _ : _ →ₗ[R] bhmvStateSpace R A genera).comp
    (SkeinModule.map R A hc.contMDiff hc.injective hc.isOrientationPreserving)

lemma collarVector_mk (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    collarVector hc R A (SkeinModule.mk (Skein.thickeningOrientation o) R A L) =
      bhmvStateSpace.vector R A (L.map hc.contMDiff hc.injective hc.injective_mfderiv) := by
  simp [collarVector, bhmvStateSpace.vector, SkeinModule.map_mk]

variable {R A}

/-- Every vector comes from the collar. -/
theorem collarVector_surjective [I.Boundaryless] : Surjective (collarVector hc R A) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 fun w hw => ?_)
  clear hw
  induction w using Submodule.Quotient.induction_on with | H z => ?_
  induction z using SkeinModule.induction_on with
  | h0 => exact zero_mem _
  | hadd x y hx hy => rw [Submodule.Quotient.mk_add]; exact add_mem hx hy
  | hmk t K =>
    let a : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨K', hiso, hdis⟩ :=
      exists_isIsotopic_disjoint_top (hc.isCompact_compl a) K
    rw [disjoint_compl_right_iff_subset] at hdis
    obtain ⟨L, hL⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K'
      (hdis.trans (image_subset_range _ _))
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_mem _ t
      ⟨SkeinModule.mk _ R A L, ?_⟩
    rw [collarVector_mk, hL]
    exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The winding signs round the holes of a link of a collar. -/
def collarSigns (c : F × openUnitInterval → standardHandlebodyUnion genera)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (q : Hole genera) : ℤˣ :=
  L.windingSign fun p => holeAngle q (c p)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The angle round a hole, read in a collar, is differentiable. -/
lemma mdifferentiable_collarAngle (hc' : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ c) (q : Hole genera) :
    MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) fun p => (holeAngle q (c p) : ℂ) :=
  (BHMVPlanar.mdifferentiable_holeAngle q).comp (hc'.mdifferentiable (by simp))

include hc in
/-- Isotopic links of a collar have the same signs. -/
lemma collarSigns_eq_of_isIsotopic {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : L.IsIsotopic L') : collarSigns c L = collarSigns c L' :=
  funext fun q => FramedLink.windingSign_eq_of_isIsotopic
    ((BHMVPlanar.continuous_holeAngle q).comp hc.contMDiff.continuous) h

/-- A flat link whose shadow crosses every curve of the diagram transversally. -/
def FramedLink.IsTransverseFlat (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (P : SimpleDiagram I F) : Prop :=
  L.IsFlat ∧ ∀ i, L.IsShadowTransverse (P.component i)

/-- The numbers of points of the shadow on the curves of the diagram. -/
def crossingNumbers (P : SimpleDiagram I F)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (i : Fin P.numComponents) : ℕ :=
  (L.shadow ∩ (P.component i).range).ncard

variable (R A) in
/-- The span of the vectors of the transversal flat links with the given signs whose crossing
numbers satisfy a condition. -/
def crossingSpan (P : SimpleDiagram I F) (σ : Hole genera → ℤˣ)
    (Q : (Fin P.numComponents → ℕ) → Prop) : Submodule R (bhmvStateSpace R A genera) :=
  Submodule.span R ((fun L => collarVector hc R A (SkeinModule.mk _ R A L)) ''
    {L | L.IsTransverseFlat P ∧ collarSigns c L = σ ∧ Q (crossingNumbers P L)})

lemma crossingSpan_mono {P : SimpleDiagram I F} {σ : Hole genera → ℤˣ}
    {Q Q' : (Fin P.numComponents → ℕ) → Prop} (h : ∀ n, Q n → Q' n) :
    crossingSpan hc R A P σ Q ≤ crossingSpan hc R A P σ Q' :=
  Submodule.span_mono (image_mono fun _ hL => ⟨hL.1, hL.2.1, h _ hL.2.2⟩)

lemma collarVector_mk_mem_crossingSpan {P : SimpleDiagram I F} {σ : Hole genera → ℤˣ}
    {Q : (Fin P.numComponents → ℕ) → Prop} {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.IsTransverseFlat P) (hσ : collarSigns c L = σ) (hQ : Q (crossingNumbers P L)) :
    collarVector hc R A (SkeinModule.mk _ R A L) ∈ crossingSpan hc R A P σ Q :=
  Submodule.subset_span ⟨L, ⟨hL, hσ, hQ⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- In the band the shadow consists of the straight strands at the given positions, from the level
`-1` to `1`. -/
def FramedLink.IsStraightAt (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (b : ℝ × ℝ → F) {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ t s : ℝ, |s| ≤ 1 → (b (t, s) ∈ L.shadow ↔ ∃ j, ∃ m : ℤ, t = x j + m)

omit [FiniteDimensional ℝ E] in
/-- A shadow that meets the core of a band just at the given distinct positions meets it as many
times. -/
lemma FramedLink.ncard_inter_of_core {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {b : ℝ × ℝ → F} {n : ℕ} {x : Fin n → ℝ}
    (h : ∀ t, b (t, 0) ∈ L.shadow ↔ ∃ j, ∃ m : ℤ, t = x j + m) (hb : IsAnnularBand I b)
    {γ : SimpleClosedCurve I F} (hcore : ∀ t, b (t, 0) = γ t) (hx : ∀ j, |x j| < 1 / 2)
    (hxi : Injective x) : (L.shadow ∩ γ.range).ncard = n := by
  have hset : L.shadow ∩ γ.range = range fun j => b (x j, 0) := by
    ext y
    refine ⟨fun ⟨hy, t, ht⟩ => ?_, ?_⟩
    · have hy' : b (t, 0) ∈ L.shadow := by rwa [hcore, show γ t = y from ht]
      obtain ⟨j, m, rfl⟩ := (h t).1 hy'
      exact ⟨j, by rw [← ht, ← hcore]; exact (hb.apply_add_int _ _ m).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(h _).2 ⟨j, 0, by simp⟩, x j, (hcore _).symm⟩
  rw [hset, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (fun i j hij => hxi ?_),
    Nat.card_fin]
  obtain ⟨-, m, hm⟩ := hb.injective_mod _ _ hij
  have h1 := abs_lt.1 (hx i)
  have h2 := abs_lt.1 (hx j)
  have hm' : |(m : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm')
  simp only [hm0, Int.cast_zero, add_zero] at hm
  exact hm.symm

omit [FiniteDimensional ℝ E] in
/-- Straight strands at distinct positions cross the core of the band once each. -/
lemma FramedLink.IsStraightAt.ncard_inter {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    {b : ℝ × ℝ → F} {n : ℕ} {x : Fin n → ℝ} (h : L.IsStraightAt b x) (hb : IsAnnularBand I b)
    {γ : SimpleClosedCurve I F} (hcore : ∀ t, b (t, 0) = γ t) (hx : ∀ j, |x j| < 1 / 2)
    (hxi : Injective x) : (L.shadow ∩ γ.range).ncard = n :=
  FramedLink.ncard_inter_of_core (fun t => h t 0 (by simp)) hb hcore hx hxi

end Canon

end
