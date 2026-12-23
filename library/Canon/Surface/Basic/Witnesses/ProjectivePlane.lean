/-
The real projective plane is not a surface of any type `(g, n, p)`.
-/
import Canon.Surface.Basic.Witnesses.Genus
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.Punctures

/-!
# The projective plane has no type

The surfaces of type `(g, n, p)` are orientable: they are the standard closed surfaces in `ℝ³`
with discs and points removed.  The real projective plane, the quotient of the unit sphere of
`ℝ³` by the antipodal map, is a compact surface without boundary that is not among them.

The argument: a compact space has no punctures, a space that is locally homeomorphic to the plane
has no boundary circles, so a type of the projective plane would make it homeomorphic to a
standard closed surface of some genus `g`.  On the projective plane every continuous complex
function without zeros is an exponential, because this holds on the sphere and a logarithm on the
sphere can be chosen even; on the standard surface of genus `g ≥ 1` there are functions without
logarithm.  So `g = 0`, but the sphere is simply connected and the projective plane is not.

## Main statements

* `Surface.IsOfType.punctures_eq_zero_of_compactSpace`: a compact surface has no punctures.
* `Surface.not_isOfType_of_antipodal`: the image of the unit sphere of `ℝ³` under a quotient map
  whose fibres are the pairs of antipodal points has no type.
* `Surface.not_isOfType_orbitRel_quotient`: the quotient of the unit sphere of `ℝ³` by the
  action of the group `{1, -1}` has no type.
-/

open Topology Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g n p : ℕ}

/-- A compact surface has no punctures: a puncture is a point of the standard surface that is a
limit of points of the surface. -/
theorem IsOfType.punctures_eq_zero_of_compactSpace [CompactSpace S] (h : IsOfType S g n p) :
    p = 0 := by
  by_contra hp
  obtain ⟨D, P, hD, -, hDP, hcard, ⟨e⟩⟩ := h
  have hne : (P : Set (standard g)).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero hp
  have hM : ∀ x : standard g, ¬ IsOpen ({x} : Set (standard g)) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (isPlanarAt_standard g x).exists_mem_ne (hx.mem_nhds rfl)
    exact hyx hy
  refine not_isCompact_compl_discs_union hM D (fun j => (hD j).continuous) P.finite_toSet hne
    hDP ?_
  have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ :=
    e.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The unit sphere of `ℝ³` is planar at each of its points. -/
theorem isPlanarAt_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsPlanarAt x := by
  have h := (isPlanarAt_homeomorph_iff (Homeomorph.setCongr standard_zero)).2
    (isPlanarAt_standard 0 ((Homeomorph.setCongr standard_zero).symm x))
  rwa [Homeomorph.apply_symm_apply] at h

/-- On the standard surface of genus zero every continuous complex function without zeros is
the exponential of a continuous function. -/
theorem exists_log_standard_zero (F : standard 0 → ℂ) (hF : Continuous F) (h0 : ∀ x, F x ≠ 0) :
    ∃ φ : standard 0 → ℂ, Continuous φ ∧ ∀ x, F x = Complex.exp (φ x) := by
  obtain ⟨m, φ, hφ, h⟩ := (ContinuousLog.isLogBasis_double (isHoleData_standard 0)).2.2.1 F hF h0
  refine ⟨φ, hφ, fun x => ?_⟩
  rw [h x, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

/-- On the standard surface of genus `g ≥ 1` some continuous complex function without zeros is
not the exponential of a continuous function. -/
theorem exists_not_log_standard (hg : 0 < g) :
    ∃ F : standard g → ℂ, Continuous F ∧ (∀ x, F x ≠ 0) ∧
      ¬ ∃ φ : standard g → ℂ, Continuous φ ∧ ∀ x, F x = Complex.exp (φ x) := by
  obtain ⟨hc, hne, -, hind⟩ := ContinuousLog.isLogBasis_double (isHoleData_standard g)
  refine ⟨_, hc (Sum.inl ⟨0, hg⟩), hne (Sum.inl ⟨0, hg⟩), fun hex => ?_⟩
  obtain ⟨φ, hφ, h⟩ := hex
  classical
  have key := hind (Pi.single (Sum.inl ⟨0, hg⟩) 1) ⟨φ, hφ, fun x => ?_⟩
  · have h1 := congrFun key (Sum.inl ⟨0, hg⟩)
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · rw [← h x, Finset.prod_eq_single (Sum.inl ⟨0, hg⟩)]
    · rw [Pi.single_eq_same, zpow_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zpow_zero]
    · intro hi
      exact absurd (Finset.mem_univ _) hi

/-- **The projective plane has no type.**  If `q` is a quotient map from the unit sphere of `ℝ³`
onto a space `Y` and the fibres of `q` are the pairs of antipodal points, then `Y` is not a
surface of genus `g` with `n` boundary circles and `p` punctures, whatever `g`, `n`, `p`. -/
theorem not_isOfType_of_antipodal {Y : Type*} [TopologicalSpace Y]
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : IsQuotientMap q)
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = -x) (g n p : ℕ) : ¬ IsOfType Y g n p := by
  intro h
  have hcomp : CompactSpace Y := hq.surjective.compactSpace hq.continuous
  have hp : p = 0 := h.punctures_eq_zero_of_compactSpace
  have hn : n = 0 := h.forall_isPlanarAt_iff.1 (isPlanarAt_of_antipodal hq hfib isPlanarAt_sphere)
  subst hp hn
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  -- logarithms exist on the sphere, hence on `Y`, hence on the standard surface of genus `g`
  have hlogS : ∀ F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ, Continuous F →
      (∀ x, F x ≠ 0) → ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
        Continuous φ ∧ ∀ x, F x = Complex.exp (φ x) := by
    intro F hF h0
    obtain ⟨φ, hφ, hφF⟩ := exists_log_standard_zero
      (fun x => F (Homeomorph.setCongr standard_zero x))
      (hF.comp (Homeomorph.setCongr standard_zero).continuous) (fun x => h0 _)
    refine ⟨fun x => φ ((Homeomorph.setCongr standard_zero).symm x),
      hφ.comp (Homeomorph.setCongr standard_zero).symm.continuous, fun x => ?_⟩
    have := hφF ((Homeomorph.setCongr standard_zero).symm x)
    rwa [Homeomorph.apply_symm_apply] at this
  have hlogY := exists_log_of_antipodal hq hfib hlogS
  have hg : g = 0 := by
    by_contra hg
    obtain ⟨F, hF, hF0, hFn⟩ := exists_not_log_standard (Nat.pos_of_ne_zero hg)
    obtain ⟨φ, hφ, hφF⟩ := hlogY (fun y => F (e y)) (hF.comp e.continuous) (fun y => hF0 _)
    refine hFn ⟨fun x => φ (e.symm x), hφ.comp e.symm.continuous, fun x => ?_⟩
    have := hφF (e.symm x)
    rwa [Homeomorph.apply_symm_apply] at this
  subst hg
  -- in genus zero the surface is simply connected
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have hs0 : SimplyConnectedSpace (standard 0) :=
    (Homeomorph.setCongr standard_zero).toHomotopyEquiv.simplyConnectedSpace
  exact not_simplyConnectedSpace_of_antipodal hq hfib e.toHomotopyEquiv.simplyConnectedSpace

/-- **The projective plane has no type.**  The quotient of the unit sphere of `ℝ³` by the
action of the two element group `{1, -1}`, the unit sphere of `ℝ`, is not a surface of genus
`g` with `n` boundary circles and `p` punctures. -/
theorem not_isOfType_orbitRel_quotient (g n p : ℕ) :
    ¬ IsOfType (MulAction.orbitRel.Quotient (Metric.sphere (0 : ℝ) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) g n p := by
  refine not_isOfType_of_antipodal (q := Quotient.mk _) isQuotientMap_quotient_mk' ?_ g n p
  intro x y
  rw [Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨c, rfl⟩
    rcases coe_unitSphere_real c with hc | hc
    · left
      apply Subtype.ext
      change (y : EuclideanSpace ℝ (Fin 3)) = (c : ℝ) • (y : EuclideanSpace ℝ (Fin 3))
      rw [hc, one_smul]
    · right
      apply Subtype.ext
      change (y : EuclideanSpace ℝ (Fin 3)) = -((c : ℝ) • (y : EuclideanSpace ℝ (Fin 3)))
      rw [hc, neg_one_smul, neg_neg]
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨⟨-1, by simp⟩, ?_⟩
      apply Subtype.ext
      change (-1 : ℝ) • (-(x : EuclideanSpace ℝ (Fin 3))) = x
      rw [neg_one_smul, neg_neg]

end Surface
