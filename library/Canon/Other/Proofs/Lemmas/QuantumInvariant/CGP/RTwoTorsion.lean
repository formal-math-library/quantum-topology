import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MaximalAbelianExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Invariance
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Translation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Uniqueness
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoClosedFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RTwoPhase
import Canon.Other.Proofs.Manifold.Torsion.Turaev
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo

/-!
# The invariant at `r = 2` is the refined torsion: the assembly

On a surgery presentation both sides are the same expression in the linking matrix, a charge and
the Alexander–Conway function of the link. So the uniqueness of the torsion and of the phase give
the uniqueness of the invariant and the equality.

## Main results

* `Canon.exp_phase_eq_of_mk_eq`: the phase factor depends on `q` modulo `1`.
* `Canon.IsTuraevTorsion.of_subdivide`: a torsion of a subdivision is one of the complex.
* `Canon.SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_glued`: the torsion of a surgery from
  that of its parts and the translation of the charge.
* `Canon.exists_isRenormalizedTwo_eq_torsion`: the equality from the values on presentations.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Topology

namespace Canon

/-- The factor `exp (π i (b + 4 q) / 2)` depends on `q` only modulo `1`. -/
theorem exp_phase_eq_of_mk_eq {q q' : ℂ} (b : ℂ)
    (h : (QuotientAddGroup.mk q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = QuotientAddGroup.mk q') :
    Complex.exp (π * Complex.I / 2 * (b + 4 * q)) =
      Complex.exp (π * Complex.I / 2 * (b + 4 * q')) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul, mul_one] at hn
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, by push_cast; linear_combination 2 * π *
      Complex.I * hn⟩

/-- A torsion of a subdivision at the subdivided Euler structure is one of the complex itself. -/
theorem IsTuraevTorsion.of_subdivide {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] [RelCWComplex.Finite (Set.univ : Set X)] [ConnectedSpace X]
    {x : X} {F : Type*} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F}
    {e : EulerStructure X} {η : HomologyOrientation X} {t : F} (X' : CellularSubdivision X)
    (ht : let φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x)) →+* F := φ
      let η' : HomologyOrientation X'.Space := η
      IsTuraevTorsion φ' (X'.eulerEquiv e) η' t) :
    IsTuraevTorsion φ e η t := by
  obtain ⟨t₀, ht₀⟩ := exists_isTuraevTorsion φ e η
  have h := (ht₀.subdivide X').unique ht
  exact h ▸ ht₀

/-- The monomial of a charge is unchanged by twice the image of the linking matrix. -/
theorem SpatialFramedLink.IsMeridianLift.exp_charge_shift {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin L.numComponents → ℂ} (ha : L.IsMeridianLift ψ c a)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) (k₀ l n : Fin L.numComponents → ℤ) :
    (∏ j, Complex.exp (((k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i : ℤ) : ℂ) *
        (π * Complex.I * a j / 2))) =
      Complex.exp (π * Complex.I * ∑ j, (l j : ℂ) * a j) *
        ∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2)) := by
  choose m hm using ha.exists_linkingMatrix_sum_eq hτ g
  have hB : ∑ j, (∑ i, (L.linkingMatrix j i : ℂ) * n i) * a j = 2 * ∑ i, (n i * m i : ℂ) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← hm i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [L.isSymm_linkingMatrix.apply i j]; ring
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ i, n i * m i, ?_⟩
  have h : ∀ j, ((k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i : ℤ) : ℂ) *
      (π * Complex.I * a j / 2) = (k₀ j : ℂ) * (π * Complex.I * a j / 2) +
        π * Complex.I * ((l j : ℂ) * a j) +
        π * Complex.I * ((∑ i, (L.linkingMatrix j i : ℂ) * n i) * a j) := fun j => by
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hB]
  push_cast
  ring

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (Set.univ : Set M)] [RelCWComplex.Finite (Set.univ : Set M)]

omit [CompactSpace M] in
/-- The torsion of a surgery from its parts: if at the Euler structure `e₀` of a subdivision it is
the product of `(-1) ^ (p + m) / ∏ (exp (π i aⱼ) - 1)` for the new cores and of `r` for the cells
off them, `r` being `(-1) ^ m` times the monomial of the charge `k₀` and `v`, and `e` subdivides to
the translate of `e₀` by a class with linking vector `l`, `k` being `k₀ + 2 l` up to twice the
image of the linking matrix, then at `e` it has the monomial of `k`. -/
theorem SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_glued
    {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M}
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin L.numComponents → ℂ} (ha : L.IsMeridianLift ψ c a)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) {η : HomologyOrientation M} {x : M}
    {e : EulerStructure M} (X' : CellularSubdivision M) {e₀ : EulerStructure X'.Space}
    {h : Abelianization (FundamentalGroup M x)} {k k₀ l n : Fin L.numComponents → ℤ}
    (he : let x' : X'.Space := x
      let h' : Abelianization (FundamentalGroup X'.Space x') := h
      h' • e₀ = X'.eulerEquiv e)
    (hl : c (hurewiczHom x (Additive.ofMul h)) =
      ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hk : ∀ j, k j = k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i) {p : ℕ} {r v : ℂ}
    (hglue : let φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x)) →+* ℂ :=
        phaseCharacter (c.comp (hurewiczHom x))
      let η' : HomologyOrientation X'.Space := η
      IsTuraevTorsion φ' e₀ η'
        ((-1) ^ p * (-1) ^ L.numComponents / (∏ j, (Complex.exp (π * Complex.I * a j) - 1)) * r))
    (hr : r = (-1) ^ L.numComponents *
      (∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2))) * v) :
    IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η
      ((-1) ^ p * (∏ j, Complex.exp ((k j : ℂ) * (π * Complex.I * a j / 2)) /
        (Complex.exp (π * Complex.I * a j) - 1)) * v) := by
  have hv : (c.comp (hurewiczHom x)) (Additive.ofMul h) =
      QuotientAddGroup.mk (∑ j, (l j : ℂ) * a j) := by
    rw [AddMonoidHom.comp_apply, hl, QuotientAddGroup.mk_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
  have hφ : phaseCharacter (c.comp (hurewiczHom x)) (MonoidAlgebra.of ℤ _ h) =
      Complex.exp (π * Complex.I * ∑ j, (l j : ℂ) * a j) := by
    show MonoidAlgebra.lift ℤ ℂ _ _ (MonoidAlgebra.of ℤ _ h) = _
    rw [MonoidAlgebra.lift_of]
    show ((Additive.toMul (phase ((c.comp (hurewiczHom x)) (Additive.ofMul h))) : ℂˣ) : ℂ) = _
    rw [hv]
    rfl
  let x' : X'.Space := x
  let h' : Abelianization (FundamentalGroup X'.Space x') := h
  let φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x')) →+* ℂ :=
    phaseCharacter (c.comp (hurewiczHom x))
  let η' : HomologyOrientation X'.Space := η
  have hglue' : IsTuraevTorsion φ' e₀ η'
      ((-1) ^ p * (-1) ^ L.numComponents / (∏ j, (Complex.exp (π * Complex.I * a j) - 1)) * r) :=
    hglue
  have hs := hglue'.smul h'
  have he' : h' • e₀ = X'.eulerEquiv e := he
  rw [he'] at hs
  suffices hval : (-1) ^ p * (∏ j, Complex.exp ((k j : ℂ) * (π * Complex.I * a j / 2)) /
      (Complex.exp (π * Complex.I * a j) - 1)) * v =
      φ' (MonoidAlgebra.of ℤ _ h') *
        ((-1) ^ p * (-1) ^ L.numComponents / (∏ j, (Complex.exp (π * Complex.I * a j) - 1)) * r) by
    refine IsTuraevTorsion.of_subdivide X' ?_
    rw [hval]
    exact hs
  show _ = phaseCharacter (c.comp (hurewiczHom x)) (MonoidAlgebra.of ℤ _ h) * _
  have h1 : ((-1 : ℂ) ^ L.numComponents) * (-1) ^ L.numComponents = 1 := by
    rw [← mul_pow]; simp
  rw [hφ, hr, Finset.prod_div_distrib, Finset.prod_congr rfl fun j _ => by rw [hk j],
    ha.exp_charge_shift hτ g k₀ l n]
  set E := Complex.exp (π * Complex.I * ∑ j, (l j : ℂ) * a j)
  set P := ∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2))
  linear_combination (norm := ring_nf) -((-1 : ℂ) ^ p * (E * P /
    ∏ j, (Complex.exp (π * Complex.I * a j) - 1)) * v) * h1

/-- For a non-zero class, if the phase has one value and on every presentation with no even lift
on a meridian the torsion is the signed monomial of the charge times the Alexander–Conway
function over the product of the `exp (π i aⱼ) - 1`, then the invariant has one value, the phase
has one value, and the invariant times the phase factor is the torsion. -/
theorem exists_isRenormalizedTwo_eq_torsion (o : ManifoldOrientation (𝓡 3) M)
    (e : EulerStructure M) (u : NonsingularVectorField 3 M) (η : HomologyOrientation M) (x : M)
    (c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hc : c ≠ 0)
    (hq : ∀ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : SphereThree → M) (σ : Fin L.numComponents → ℝ × ℂ → M)
        (k : Fin L.numComponents → ℤ) (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
        (L' : SpatialFramedLink)
        (τ' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ' : SphereThree → M) (σ' : Fin L'.numComponents → ℝ × ℂ → M)
        (k' : Fin L'.numComponents → ℤ) (q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)),
      L.toLink.IsSurgeryGluing o τ ψ σ → L.IsSpincPhase o τ ψ σ u k c q →
      L'.toLink.IsSurgeryGluing o τ' ψ' σ' → L'.IsSpincPhase o τ' ψ' σ' u k' c q' → q = q')
    (htorsion : ∀ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ →
        EuclideanSpace ℝ (Fin 3))
        (ψ : SphereThree → M) (σ : Fin L.numComponents → ℝ × ℂ → M)
        (k : Fin L.numComponents → ℤ) (a : Fin L.numComponents → ℂ)
        (f : (Fin L.numComponents → ℂ) → ℂ),
      L.toLink.HasTubeFramings τ L.framingNumber → L.toLink.HasCharge o τ ψ σ u k →
      L.IsMeridianLift ψ c a → (∀ i, ∀ j : ℤ, a i ≠ 2 * j) →
      L.toLink.IsAlexanderConwayFunction f →
        IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η
          ((-1) ^ L.sigmaPos *
            (∏ j, Complex.exp ((k j : ℂ) * (π * Complex.I * a j / 2)) /
              (Complex.exp (π * Complex.I * a j) - 1)) *
            f (fun j => π * Complex.I * a j / 2))) :
    ∃ z q : ℂ,
      (∀ z', (∃ (D : SurgeryRibbonDiagram 2)
          (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink),
          (ColouredTriple.ofClosed ⟨M, o⟩ c).IsRenormalizedTwo D g L z') ↔ z' = z) ∧
        (∀ q', (∃ (L : SpatialFramedLink)
            (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
            (σ : Fin L.numComponents → ℝ × ℂ → M) (k : Fin L.numComponents → ℤ),
            L.toLink.IsSurgeryGluing o τ ψ σ ∧ L.IsSpincPhase o τ ψ σ u k c q') ↔
              q' = QuotientAddGroup.mk q) ∧
          ∀ t, IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η t ↔ t = z * Complex.exp
            (π * Complex.I / 2 *
            (1 + (Module.finrank ℤ (singularHomology 1 M) : ℂ) + 4 * q)) := by
  set b := Module.finrank ℤ (singularHomology 1 M) with hb
  -- one presentation gives a phase and the torsion
  have key : ∀ (D : SurgeryRibbonDiagram 2)
      (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : SpatialFramedLink) (z : ℂ),
      (ColouredTriple.ofClosed ⟨M, o⟩ c).IsRenormalizedTwo D g L z →
      ∃ q : ℂ, (∃ (L : SpatialFramedLink)
          (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
          (σ : Fin L.numComponents → ℝ × ℂ → M) (k : Fin L.numComponents → ℤ),
          L.toLink.IsSurgeryGluing o τ ψ σ ∧
            L.IsSpincPhase o τ ψ σ u k c (QuotientAddGroup.mk q)) ∧
        IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η
          (z * Complex.exp (π * Complex.I / 2 * (1 + (b : ℂ) + 4 * q))) := by
    intro D g L z h
    obtain ⟨τ, ψ, σ, a, f, hτ, hg, ha, ha', hf, hz⟩ := h.exists_closedFormula
    obtain ⟨k, hk⟩ := hg.exists_hasCharge u
    refine ⟨surgeryQuadratic L.linkingMatrix (chernVectorOfCharge L.linkingMatrix k) a,
      ⟨L, τ, ψ, σ, k, hg, hτ, hk, a, ha, rfl⟩, ?_⟩
    have hnull : b + L.sigmaPos + L.sigmaNeg = L.numComponents := by
      rw [add_assoc, hb, ← toNat_bettiNumber_rat]
      exact SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma
        (o := o) ⟨L, L.isIsotopicUnoriented_refl, τ, ψ, σ, hτ, hg⟩
    rw [renormalizedTwo_mul_phase_eq L.linkingMatrix L.isSymm_linkingMatrix k a f hf.apply_neg
      ha' b L.sigmaPos L.sigmaNeg hnull _ z _ rfl rfl hz]
    exact htorsion L τ ψ σ k a f hτ hk ha ha' hf
  obtain ⟨D, g, L, z, hz⟩ :=
    ColouredTriple.exists_isRenormalizedTwo_ofClosed (⟨M, o⟩ : ClosedOrientedManifold 3) c hc
  obtain ⟨q, ⟨L₀, τ, ψ, σ, k, hg, hphase⟩, ht⟩ := key D g L z hz
  have hphase' : ∀ q', (∃ (L : SpatialFramedLink)
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → M)
      (σ : Fin L.numComponents → ℝ × ℂ → M) (k : Fin L.numComponents → ℤ),
      L.toLink.IsSurgeryGluing o τ ψ σ ∧ L.IsSpincPhase o τ ψ σ u k c q') →
        q' = QuotientAddGroup.mk q := fun q' ⟨L', τ', ψ', σ', k', hg', hq'⟩ =>
    hq L' τ' ψ' σ' k' q' L₀ τ ψ σ k _ hg' hq' hg hphase
  refine ⟨z, q, fun z' => ⟨fun ⟨D', g', L', hz'⟩ => ?_, fun h => h ▸ ⟨D, g, L, hz⟩⟩,
    fun q' => ⟨hphase' q', fun h => h ▸ ⟨L₀, τ, ψ, σ, k, hg, hphase⟩⟩,
    fun t => ⟨fun h => h.unique ht, fun h => h ▸ ht⟩⟩
  obtain ⟨q', hq', ht'⟩ := key D' g' L' z' hz'
  have h := ht'.unique ht
  rw [exp_phase_eq_of_mk_eq (1 + (b : ℂ)) (hphase' _ hq')] at h
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h

end Canon
