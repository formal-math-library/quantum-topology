/-
Tests of the space of fibres of a Seifert fibration.
-/
import Canon.Lemmas.FurtherTheory.SeifertInvariants.WeightedSphere
import Canon.Lemmas.Links3.Seifert.RegularPoints
import Canon.Published3.Seifert.Base

/-!
# The base of a Seifert fibration, tested

The projection of a fibred solid torus is a quotient map onto the disc whose point inverses are
the fibres; over the centre lies the core.

A point of the base is exceptional when no local trivialisation of the projection exists there.  In
the solid torus of type `(p, q)` this is the core for `q > 1` and no fibre for `q = 1`; on the
boundary there is never one.  In a closed manifold the exceptional points are the cores of
multiplicity at least two of the tubes from which the Seifert invariants are computed.  So the
three-sphere with the circle action of weights `a, b > 1` has two.

The base is a surface, and its interior is the interior of this surface.
-/

namespace Published3.SeifertBaseSanity

open Manifold3 Metric Set Topology Bundle Published3.Seifert
open scoped Manifold

/-! ### The projection of a fibred solid torus -/

/-- Two points have one image exactly when they lie on one fibre. -/
theorem orbitMap_eq_iff {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (x y : closedBall (0 : ℂ) 1 × Circle) :
    orbitMap p q x = orbitMap p q y ↔ fibredSolidTorus p q x y := by
  refine Subtype.ext_iff.trans ((tubeProj_eq_iff (p := p) (q := q) (a := ((x.1 : ℂ), x.2))
    (b := ((y.1 : ℂ), y.2)) hpq hq).trans (exists_congr fun θ => ?_))
  simp [tubeAct, Prod.ext_iff]

/-- The disc carries the quotient topology. -/
theorem isQuotientMap_orbitMap (p : ℤ) {q : ℕ} (hq : q ≠ 0) : IsQuotientMap (orbitMap p q) :=
  (NormalSurfaces.SeifertBase.continuous_toDisc p q).isClosedMap.isQuotientMap
    (NormalSurfaces.SeifertBase.continuous_toDisc p q)
    (NormalSurfaces.SeifertBase.toDisc_surjective p hq)

/-- The space of fibres of a fibred solid torus is a disc. -/
theorem exists_homeomorph_disc {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ h : Quotient (fibredSolidTorus p q) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ x, h (Quotient.mk _ x) = orbitMap p q x := by
  have hker : ∀ x y, orbitMap p q x = orbitMap p q y ↔ fibredSolidTorus p q x y :=
    orbitMap_eq_iff hpq hq
  let f : Quotient (fibredSolidTorus p q) → closedBall (0 : ℂ) 1 :=
    Quotient.lift (orbitMap p q) fun x y h => (hker x y).2 h
  have hf : Continuous f := (isQuotientMap_orbitMap p hq).continuous.quotient_lift _
  have hbij : Function.Bijective f := by
    refine ⟨fun a b => ?_, fun v => ?_⟩
    · induction a, b using Quotient.inductionOn₂ with
      | h x y => exact fun h => Quotient.sound ((hker x y).1 h)
    · obtain ⟨x, hx⟩ := (isQuotientMap_orbitMap p hq).surjective v
      exact ⟨Quotient.mk _ x, hx⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun _ => rfl⟩

/-- Over the centre of the disc lies the core of the solid torus. -/
theorem orbitMap_eq_zero_iff (p : ℤ) {q : ℕ} (hq : q ≠ 0) (x : closedBall (0 : ℂ) 1 × Circle) :
    (orbitMap p q x : ℂ) = 0 ↔ (x.1 : ℂ) = 0 :=
  tubeProj_eq_zero_iff (p := p) (a := ((x.1 : ℂ), x.2)) hq

/-- For the product fibration, of type `(0, 1)`, the projection is the one to the disc. -/
theorem orbitMap_zero_one : orbitMap 0 1 = Prod.fst := by
  ext x
  simp [orbitMap]

/-- The projection for the type `(1, 3)` does not collapse the fibres of type `(-1, 3)`. -/
theorem not_orbitMap_mirror : ¬ ∀ x y, fibredSolidTorus (-1) 3 x y →
    orbitMap 1 3 x = orbitMap 1 3 y := by
  intro h
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h1 := h (⟨1, by simp⟩, 1)
    (⟨(i⁻¹ : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, i ^ 3)
    ⟨i, by simp, by simp⟩
  have hi : (i : ℂ) = Complex.I := rfl
  have h2 := congrArg Subtype.val h1
  simp only [orbitMap, Circle.coe_inv, hi, Complex.inv_I, one_pow, inv_one, zpow_neg, zpow_one,
    Circle.coe_one, mul_one, Circle.coe_pow] at h2
  norm_num [pow_succ, Complex.ext_iff] at h2

/-! ### Regular and exceptional points -/

variable {M : Type*} [TopologicalSpace M]

/-- A point of the base is regular exactly when the projection is a trivial circle bundle over a
neighbourhood of it. -/
theorem mem_regularPoints_iff (S : SeifertFibration M) (b : Quotient S.fibres) :
    b ∈ regularPoints S ↔ ∃ e : Trivialization Circle (Quotient.mk S.fibres), b ∈ e.baseSet :=
  ⟨exists_trivialization, fun ⟨e, he⟩ => mem_regularPoints_of_trivialization e he⟩

/-- A point of the base is exceptional exactly when no local trivialisation exists there. -/
theorem mem_exceptionalPoints_iff (S : SeifertFibration M) (b : Quotient S.fibres) :
    b ∈ exceptionalPoints S ↔
      ∀ e : Trivialization Circle (Quotient.mk S.fibres), b ∉ e.baseSet := by
  rw [exceptionalPoints, mem_compl_iff, mem_regularPoints_iff, not_exists]

/-- Exceptional points lie in the interior of the base. -/
theorem exceptionalPoints_subset (S : SeifertFibration M) :
    exceptionalPoints S ⊆ baseInterior S := fun b hb =>
  NormalSurfaces.SeifertBase.exceptional_subset_baseInterior S
    ((mem_exceptionalPoints_iff S b).1 hb)

/-- A compact 3-manifold has finitely many exceptional fibres. -/
theorem finite_exceptionalPoints [CompactSpace M] (S : SeifertFibration M) :
    (exceptionalPoints S).Finite :=
  (NormalSurfaces.SeifertBase.finite_exceptional S).subset fun b hb =>
    (mem_exceptionalPoints_iff S b).1 hb

/-- In a 3-manifold without boundary the exceptional fibres are the cores of the tubes `V₁, …, V_r`
from which the Seifert invariants are read. -/
theorem exceptionalPoints_eq_of_isTubeSystem [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : SeifertFibration M} {r : ℕ} {V : Fin (r + 1) → S.FibredTube} (hV : S.IsTubeSystem V) :
    exceptionalPoints S = range fun i : Fin r => Quotient.mk S.fibres (V i.succ).centre := by
  have hM : baseInterior S = univ := by
    rw [baseInterior, TopManifold.boundary_eq_empty_of_chartedSpace, image_empty, compl_empty]
  rw [exceptionalPoints, ← inter_univ (regularPoints S), ← hM, ← regularPart_eq]
  ext b
  rw [mem_compl_iff, hV.mem_regularPart_iff]
  simp only [not_forall, not_not, mem_range, eq_comm]
  rfl

/-- In the fibred solid torus of type `(p, q)` with `q > 1` the core is the only exceptional
fibre. -/
theorem exceptionalPoints_solidTorus {p : ℤ} {q : ℕ} (hpq : IsCoprime p q) (hq : 1 < q) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q ∧
      exceptionalPoints S = {Quotient.mk S.fibres (⟨0, by simp⟩, 1)} := by
  have hq0 : q ≠ 0 := by omega
  obtain ⟨S, hS⟩ := exists_solidTorus hpq hq0
  refine ⟨S, hS, ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : Quotient S.fibres ≃ₜ closedBall (0 : ℂ) 1,
      ∀ x, h (Quotient.mk _ x) = orbitMap p q x := by
    rw [hS]
    exact exists_homeomorph_disc hpq hq0
  let D : NormalSurfaces.SeifertBase.DiscChart S :=
    { p := p
      q := q
      torus := id
      disc := h.symm
      q_ne_zero := hq0
      isCoprime := hpq
      isClosedEmbedding_torus := .id
      isClosedEmbedding_disc := h.symm.isClosedEmbedding
      fibreMk_torus := fun a => (h.symm_apply_eq.2 (hh a).symm).symm
      preimage_range := by simp }
  have hD : ∀ v, D.disc v ∈ interior (range D.disc) := fun v => by
    rw [show range D.disc = univ from h.symm.range_coe, interior_univ]
    exact mem_univ _
  have : T2Space (Quotient S.fibres) := S.t2Space_fibreSpace
  refine subset_antisymm (fun b hb => ?_) (singleton_subset_iff.2 fun hb => ?_)
  · have h0 : (h b : ℂ) = 0 := by
      by_contra h0
      obtain ⟨e, he⟩ := D.exists_trivialization h0 (hD _)
      exact (mem_exceptionalPoints_iff S b).1 hb e (by rwa [← h.symm_apply_apply b])
    refine h.injective (Subtype.ext (h0.trans ?_))
    rw [hh]
    exact ((orbitMap_eq_zero_iff p hq0 _).2 rfl).symm
  · have hi : Quotient.mk S.fibres (⟨0, by simp⟩, 1) ∈ baseInterior S := by
      rintro ⟨y, hy, hyb⟩
      rw [TopManifold.boundary_solidTorus] at hy
      have h1 := (hh y).symm.trans ((congrArg h hyb).trans (hh _))
      have h2 := (orbitMap_eq_zero_iff p hq0 y).1
        (h1 ▸ (orbitMap_eq_zero_iff p hq0 _).2 rfl)
      rw [mem_ofPred_eq, h2, norm_zero] at hy
      exact zero_ne_one hy
    obtain ⟨φ, j, hφ, hj⟩ := exists_isRegularDisc hb hi
    have hT : S.IsTube p q SeifertFibration.FibredTube.discCoord :=
      ⟨(isOpenEmbedding_closedBall_of_lt (h := fun z => ⟨discMap 0 1 z, ball_subset_closedBall
        (discMap_mem_ball 0 one_pos z)⟩) (isOpenEmbedding_discMap 0 one_pos)).prodMap .id, hpq,
        hq0, fun a x => by
          rw [hS, fibredSolidTorus_rel_iff]
          simp only [SeifertFibration.FibredTube.solidTorusAct_discCoord]⟩
    obtain ⟨k, hk, hkφ, -⟩ := hT.exists_chart
    refine hq.ne' (SeifertFibration.IsTubeChart.multiplicity_eq ⟨hT, hk, hkφ⟩
      ⟨hφ.isTube, hφ.isOpenEmbedding, fun a => by simp [tubeProj, hφ.fibreMk_eq]⟩ ?_)
    have hk0 := hkφ (0, 1)
    rw [(tubeProj_eq_zero_iff (p := p) hq0).2 rfl] at hk0
    rw [hj, hk0]
    simp [SeifertFibration.FibredTube.discCoord, discMap_zero, SeifertFibration.fibreMk]

/-- The fibred solid torus of type `(p, 1)` has no exceptional fibre. -/
theorem exceptionalPoints_solidTorus_one (p : ℤ) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p 1 ∧
      exceptionalPoints S = ∅ := by
  obtain ⟨S, hS⟩ := exists_solidTorus (p := p) (q := 1) (by simp [isCoprime_one_right]) one_ne_zero
  rw [Nat.cast_one] at hS
  refine ⟨S, hS, ?_⟩
  rw [exceptionalPoints, compl_empty_iff, eq_univ_iff_forall]
  refine fun b => ⟨univ, (Homeomorph.Set.univ _).trans (solidTorusTwist (-p)), Filter.univ_mem,
    fun _ _ _ _ => mem_univ _, ?_⟩
  have h := comap_solidTorusTwist p 1 (-p)
  rw [mul_one, add_neg_cancel] at h
  rw [hS, ← h]
  rfl

/-- The three-sphere with the fibres `{(θ ^ a * u, θ ^ b * v) | θ ∈ S¹}`, for coprime `a, b > 1`,
has two exceptional fibres. -/
theorem ncard_exceptionalPoints_sphere {a b : ℕ} (hab : a.Coprime b) (ha : 1 < a) (hb : 1 < b) :
    ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x y, S.fibres x y ↔ ∃ θ : Circle,
        (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ (a : ℤ) : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) ∧
          (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ (b : ℤ) : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ)) ∧
      (exceptionalPoints S).ncard = 2 := by
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hab
  obtain ⟨S, hS⟩ := exists_seifertFibration_sphere (Nat.isCoprime_iff_coprime.2 hab)
    (by omega) (by omega)
  refine ⟨S, hS, ?_⟩
  have hS' : ∀ x y, S.fibres x y ↔ WeightedAction.IsOrbit a b x y := hS
  obtain ⟨-, r, V, -, β, hV, -, -, -, -, hr⟩ :=
    WeightedAction.hasInvariants hS' hab (by omega) (by omega) hxy
  have hr' := congrArg Multiset.card hr
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hr'
  rw [exceptionalPoints_eq_of_isTubeSystem hV, ← image_univ]
  refine (ncard_image_of_injective univ
    (hV.injective_centre.comp (Fin.succ_injective r))).trans ?_
  rw [ncard_univ, Nat.card_fin, ← hr']
  simp [Multiset.filter_singleton, ha.ne', hb.ne']

/-! ### The interior of the base -/

/-- The base is a surface, whose boundary points are the fibres on the boundary. -/
theorem boundary_base (S : SeifertFibration M) :
    TopManifold.boundary 2 (Quotient S.fibres) = (baseInterior S)ᶜ := by
  have : T2Space (Quotient S.fibres) := S.t2Space_fibreSpace
  ext b
  obtain ⟨D, hD⟩ := NormalSurfaces.SeifertBase.exists_discChart S b
  obtain ⟨v, rfl⟩ := interior_subset hD
  have hO : IsOpen (D.disc ⁻¹' interior (range D.disc)) :=
    isOpen_interior.preimage D.isClosedEmbedding_disc.continuous
  have hi : IsOpenEmbedding fun u : D.disc ⁻¹' interior (range D.disc) => D.disc u := by
    refine ⟨D.isClosedEmbedding_disc.isEmbedding.comp .subtypeVal, ?_⟩
    convert isOpen_interior (s := range D.disc) using 1
    ext c
    refine ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hc => ?_⟩
    obtain ⟨w, rfl⟩ := interior_subset hc
    exact ⟨⟨w, hc⟩, rfl⟩
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hi ⟨v, hD⟩
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 2) hO.isOpenEmbedding_subtypeVal
    ⟨v, hD⟩
  rw [h1, ← h2, TopManifold.boundary_complexClosedBall, mem_compl_iff]
  refine Iff.trans ?_ (not_congr (D.mem_baseInterior_iff hD)).symm
  exact ⟨fun h => h.not_lt, fun h => le_antisymm (mem_closedBall_zero_iff.1 v.2) (not_lt.1 h)⟩

/-- Without boundary every point of the base is interior, and conversely. -/
theorem baseInterior_eq_univ_iff (S : SeifertFibration M) :
    baseInterior S = univ ↔ TopManifold.boundary 3 M = ∅ := by
  rw [baseInterior, compl_univ_iff, image_eq_empty]

end Published3.SeifertBaseSanity
