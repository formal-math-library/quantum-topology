import Canon.Other.Proofs.Lemmas.Algebra.TriangularEigenBasis
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SignReduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# The eigenbasis of the curves of a diagram

When the flat diagrams of even class are triangular for the operators of the curves of a diagram
with meridian discs, reduce outside a set of even crossing numbers and have one class modulo
fewer crossings for each member of the set, and the dimension is large enough, the space of the
surface has a basis of joint eigenvectors indexed by the set.

## Main results

* `Canon.loopEigen_injOn`: at odd level the values separate the even colours;
* `Canon.exists_basis_of_crossingSpan`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

open Skein.Encircling (loopEigen)
open BHMVPlanar (Hole holeAngle LoopKind)

/-- At a primitive root of odd order `N` the values of loops separate the even colours up to
`N - 2`. -/
theorem loopEigen_injOn {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N)
    (hA : IsPrimitiveRoot (A : K) N) :
    Set.InjOn (loopEigen A) {k | Even k ∧ k ≤ N - 2} := by
  rintro s ⟨hs2, hs⟩ t ⟨ht2, ht⟩ h
  set a := (A : K) ^ (2 * s + 2) with ha
  set b := (A : K) ^ (2 * t + 2) with hb
  have ha0 : a ≠ 0 := pow_ne_zero _ A.ne_zero
  have hb0 : b ≠ 0 := pow_ne_zero _ A.ne_zero
  have h' : a + a⁻¹ = b + b⁻¹ := by
    simp only [loopEigen, Units.val_inv_eq_inv_val, inv_pow, ← ha, ← hb] at h
    linear_combination -h
  obtain ⟨u, rfl⟩ := hs2
  obtain ⟨v, rfl⟩ := ht2
  obtain ⟨w, rfl⟩ := hN
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · omega
  have hu : u + u + 1 ≤ 2 * w := by omega
  have hv : v + v + 1 ≤ 2 * w := by omega
  rcases mul_eq_zero.1 (show (a - b) * (a * b - 1) = 0 by
    field_simp at h'
    linear_combination h') with h1 | h1
  · have hmod := pow_inj_mod.1 (show A ^ (2 * (u + u) + 2) = A ^ (2 * (v + v) + 2) from
      Units.ext (by simpa using sub_eq_zero.1 h1))
    rw [← (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf] at hmod
    have e1 := Nat.mod_add_div (2 * (u + u) + 2) (2 * w + 1)
    have e2 := Nat.mod_add_div (2 * (v + v) + 2) (2 * w + 1)
    rw [hmod] at e1
    have l1 : (2 * (u + u) + 2) / (2 * w + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    have l2 : (2 * (v + v) + 2) / (2 * w + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    interval_cases hq1 : (2 * (u + u) + 2) / (2 * w + 1) <;>
      interval_cases hq2 : (2 * (v + v) + 2) / (2 * w + 1) <;> omega
  · rw [sub_eq_zero, ha, hb, ← pow_add] at h1
    obtain ⟨r, hr⟩ := hA.dvd_of_pow_eq_one _ h1
    have : r < 4 := by nlinarith
    interval_cases r <;> omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  {genera : List ℕ} {o : ManifoldOrientation I F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

/-- The flat diagrams of even class span the space of the surface. -/
theorem span_collarVector_even_eq_top {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N)
    (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    (P : SimpleDiagram I F)
    (hflat : ∀ L, collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) fun _ => True) :
    crossingSpan hc K A P 1 (fun _ => True) = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := K) (A := A) hc
  rw [eq_top_iff, ← BHMVPlanar.span_vector_even_eq_top hN hN3 hA (genera := genera) fun q =>
    let ⟨x, hx⟩ := (BHMVPlanar.longitudeKind q.1 q.2).exists_apply_vector hΦ
    ⟨Φ x, hx⟩]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L', hL', rfl⟩
  let a : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨K', hiso, hdis⟩ := exists_isIsotopic_disjoint_top (hc.isCompact_compl a) L'
  rw [disjoint_compl_right_iff_subset] at hdis
  obtain ⟨L, hL⟩ := FramedLink.exists_map_eq hc.contMDiff hc.injective hc.bijective_mfderiv K'
    (hdis.trans (image_subset_range _ _))
  have hsign : collarSigns c L = 1 := funext fun q => by
    rw [Pi.one_apply, ← hL' q,
      FramedLink.windingSign_eq_of_isIsotopic (BHMVPlanar.continuous_holeAngle q) hiso, ← hL]
    rfl
  have hmem := hflat L
  rw [collarVector_mk, hL, hsign] at hmem
  rw [SetLike.mem_coe, show bhmvStateSpace.vector K A L' = bhmvStateSpace.vector K A K' from
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso)]
  exact hmem

/-- A basis of joint eigenvectors of the operators of the curves, from the properties of the flat
diagrams of even class. -/
theorem exists_basis_of_crossingSpan {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N)
    (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    (P : SimpleDiagram I F)
    (d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera)
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (S : Finset (Fin P.numComponents → ℕ)) (hS : ∀ m ∈ S, ∀ i, Even (m i) ∧ m i ≤ N - 2)
    (h0 : (0 : Fin P.numComponents → ℕ) ∈ S)
    (hflat : ∀ L, collarVector hc K A (SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) fun _ => True)
    (heven : ∀ L, L.IsTransverseFlat P → collarSigns c L = 1 →
      ∀ i, Even (crossingNumbers P L i))
    (htri : ∀ i T, IsTQFTOperator hc (P.component i).flatLift T → ∀ L, L.IsTransverseFlat P →
      collarSigns c L = 1 →
        T (collarVector hc K A (SkeinModule.mk _ K A L)) -
            loopEigen A (crossingNumbers P L i) • collarVector hc K A (SkeinModule.mk _ K A L) ∈
          crossingSpan hc K A P 1 fun m => m i < crossingNumbers P L i ∧
            ∀ j ≠ i, m j = crossingNumbers P L j)
    (hbig : ∀ i L, L.IsTransverseFlat P → collarSigns c L = 1 →
      N - 1 ≤ crossingNumbers P L i → collarVector hc K A (SkeinModule.mk _ K A L) ∈
        crossingSpan hc K A P 1 (· < crossingNumbers P L))
    (hbad : ∀ L, L.IsTransverseFlat P → collarSigns c L = 1 →
      (∀ i, Even (crossingNumbers P L i) ∧ crossingNumbers P L i ≤ N - 2) →
      crossingNumbers P L ∉ S → collarVector hc K A (SkeinModule.mk _ K A L) ∈
        crossingSpan hc K A P 1 (· < crossingNumbers P L))
    (hone : ∀ m ∈ S, ∃ w, ∀ L, L.IsTransverseFlat P → collarSigns c L = 1 →
      crossingNumbers P L = m → collarVector hc K A (SkeinModule.mk _ K A L) ∈
        (K ∙ w) ⊔ crossingSpan hc K A P 1 (· < m))
    (hlow : S.card ≤ finrank K (bhmvStateSpace K A genera)) :
    ∃ b : Basis S K (bhmvStateSpace K A genera),
      b ⟨0, h0⟩ = bhmvStateSpace.vector K A (FramedLink.emptyLink _ _) ∧
        ∀ i, ∃ T, IsTQFTOperator hc (P.component i).flatLift T ∧
          ∀ m : S, T (b m) = loopEigen A ((m : Fin P.numComponents → ℕ) i) • b m := by
  classical
  have := BHMVPlanar.finite_bhmvStateSpace_of_odd hN hN3 hA genera
  obtain ⟨Φ, T, hΦ, hT, -, hcomm, -, -, -⟩ :=
    BHMVPlanar.exists_meridianFamily (R := K) (A := A) hc P d hd
  let X := {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) //
    L.IsTransverseFlat P ∧ collarSigns c L = 1}
  obtain ⟨v, hv⟩ : ∃ v : X → bhmvStateSpace K A genera,
      ∀ x, v x = collarVector hc K A (SkeinModule.mk _ K A x.1) := ⟨_, fun _ => rfl⟩
  have hspanQ : ∀ Q, crossingSpan hc K A P 1 Q =
      Submodule.span K (v '' {y : X | Q (crossingNumbers P y.1)}) := fun Q => by
    refine congrArg (Submodule.span K) (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨L, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨L, h1, h2⟩, h3, hv _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨x.2.1, x.2.2, hx⟩, (hv x).symm⟩
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← span_collarVector_even_eq_top hN hN3 hA hc P hflat]
    exact (hspanQ _).le.trans (Submodule.span_mono (image_subset_range _ _))
  have hempty : collarVector hc K A (SkeinModule.mk _ K A (FramedLink.emptyLink _ _)) =
      bhmvStateSpace.vector K A (FramedLink.emptyLink _ _) := by
    rw [collarVector_mk]
    exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq
        (by simp [FramedLink.support, FramedLink.emptyLink, FramedLink.map])))
  have himage : (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).image = ∅ := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  let x₀ : X := ⟨FramedLink.emptyLink _ _,
    ⟨⟨fun i => i.elim0, himage ▸ injOn_empty _⟩, fun _ i => i.elim0⟩,
    funext fun q => by
      rw [collarSigns, FramedLink.windingSign]
      exact Finset.prod_eq_one fun i _ => Fin.elim0 i⟩
  have hn0 : crossingNumbers P x₀.1 = 0 :=
    funext fun i => by simp [x₀, crossingNumbers, FramedLink.shadow, himage]
  have htri' : ∀ (x : X) i, T i (v x) - loopEigen A (crossingNumbers P x.1 i) • v x ∈
      Submodule.span K (v '' {y | crossingNumbers P y.1 i < crossingNumbers P x.1 i ∧
        ∀ j ≠ i, crossingNumbers P y.1 j = crossingNumbers P x.1 j}) := fun x i => by
    have h := htri i (T i) (hT i) x.1 x.2.1 x.2.2
    rw [hspanQ, ← hv] at h
    exact h
  have hout : ∀ x : X, crossingNumbers P x.1 ∉ S →
      v x ∈ Submodule.span K (v '' {y | crossingNumbers P y.1 < crossingNumbers P x.1}) :=
    fun x hx => by
      suffices h : collarVector hc K A (SkeinModule.mk _ K A x.1) ∈
          crossingSpan hc K A P 1 (· < crossingNumbers P x.1) by
        rwa [hspanQ, ← hv] at h
      by_cases hle : ∀ i, crossingNumbers P x.1 i ≤ N - 2
      · exact hbad x.1 x.2.1 x.2.2 (fun i => ⟨heven x.1 x.2.1 x.2.2 i, hle i⟩) hx
      · simp only [not_forall, not_le] at hle
        obtain ⟨i, hi⟩ := hle
        exact hbig i x.1 x.2.1 x.2.2 (by omega)
  have hone' : ∀ m ∈ S, ∃ w, ∀ x : X, crossingNumbers P x.1 = m →
      v x ∈ (K ∙ w) ⊔ Submodule.span K (v '' {y | crossingNumbers P y.1 < m}) := fun m hm => by
    obtain ⟨w, hw⟩ := hone m hm
    refine ⟨w, fun x hx => ?_⟩
    have h := hw x.1 x.2.1 x.2.2 hx
    rwa [hspanQ, ← hv] at h
  obtain ⟨b, hb0, hb⟩ := exists_basis_jointEigenvector_of_triangular hcomm
    (fun s hs t ht i h => loopEigen_injOn hN hA (hS s hs i) (hS t ht i) h) hspan htri' hout hone'
    hlow (x₀ := x₀) hn0 h0
    (by rw [hv, hempty]; exact BHMVPlanar.vector_empty_ne_zero A)
  exact ⟨b, hb0.trans ((hv x₀).trans hempty), fun i => ⟨T i, hT i, hb i⟩⟩

end Canon
