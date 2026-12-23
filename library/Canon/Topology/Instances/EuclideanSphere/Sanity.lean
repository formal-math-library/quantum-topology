import Canon.Topology.Instances.EuclideanSphere
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactification.OnePoint.Sphere

namespace EuclideanSphereSanity

open EuclideanSpace OnePoint

/-- `Sⁿ` is compact and Hausdorff. -/
theorem compactSpace_t2Space (n : ℕ) :
    CompactSpace (onePointSphere n).1 ∧ T2Space (onePointSphere n).1 :=
  ⟨inferInstance, inferInstance⟩

/-- The basepoint of `Sⁿ` is not a point of `ℝⁿ`: it is the point that is added. -/
theorem coe_ne_basepoint (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ((x : OnePoint (EuclideanSpace ℝ (Fin n))) : (onePointSphere n).1) ≠ (onePointSphere n).2 :=
  coe_ne_infty x

/-- The basepoint of `Sⁿ` is the point at infinity of `ℝⁿ`: a sequence of points of `ℝⁿ` whose
norms tend to infinity converges to it in `Sⁿ`. -/
theorem tendsto_basepoint_of_tendsto_norm_atTop (n : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin n))
    (hu : Filter.Tendsto (fun k => ‖u k‖) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k => ((u k : OnePoint (EuclideanSpace ℝ (Fin n))) : (onePointSphere n).1))
      Filter.atTop (nhds (onePointSphere n).2) := by
  have h1 : Filter.Tendsto u Filter.atTop (Filter.coclosedCompact (EuclideanSpace ℝ (Fin n))) := by
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 hu
  exact tendsto_coe_infty.comp h1

/-- Stereographic projection: `Sⁿ` is homeomorphic to the set of the points of norm `1` of the
Euclidean space `ℝⁿ⁺¹`, and the basepoint `∞` goes to the pole `(0, …, 0, 1)`. -/
theorem exists_homeomorph_norm_eq_one (n : ℕ) :
    ∃ h : (onePointSphere n).1 ≃ₜ {x : EuclideanSpace ℝ (Fin (n + 1)) // ‖x‖ = 1},
      (h (onePointSphere n).2 : EuclideanSpace ℝ (Fin (n + 1))) =
        EuclideanSpace.single (Fin.last n) 1 := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hv₀ : v ≠ 0 := fun h0 => by simp [h0] at hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) hv₀]; simp
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hV
  refine ⟨(e.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)).trans
    (Homeomorph.setCongr (Set.ext fun x => mem_sphere_zero_iff_norm)), ?_⟩
  simp only [Homeomorph.trans_apply, Homeomorph.onePointCongr_apply, OnePoint.map_infty,
    onePointHyperplaneHomeoUnitSphere, equivOfIsEmbeddingOfRangeEq_apply_infty]
  rfl

/-- `S⁰` has exactly two points: the basepoint `∞` and the one point of `ℝ⁰`. -/
theorem card_onePointSphere_zero : Nat.card (onePointSphere 0).1 = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨∞, ((0 : EuclideanSpace ℝ (Fin 0)) : OnePoint _),
    infty_ne_coe _, Set.eq_univ_of_forall fun c => ?_⟩
  induction c using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe x => exact Or.inr (by rw [Subsingleton.elim x 0]; rfl)

/-- `Sⁿ` is connected for `n ≥ 1`. -/
theorem connectedSpace_onePointSphere_succ (n : ℕ) :
    ConnectedSpace (onePointSphere (n + 1)).1 :=
  inferInstance

/-- The two-point sphere `S⁰` is not connected. -/
theorem not_preconnectedSpace_onePointSphere_zero :
    ¬ PreconnectedSpace (onePointSphere 0).1 := by
  intro h
  have hc : IsClopen (((↑) : EuclideanSpace ℝ (Fin 0) →
      OnePoint (EuclideanSpace ℝ (Fin 0))) '' Set.univ) :=
    ⟨isClosed_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩,
      isOpenEmbedding_coe.isOpenMap _ isOpen_univ⟩
  rcases isClopen_iff.1 hc with h0 | h1
  · exact (Set.univ_nonempty.image _).ne_empty h0
  · exact infty_notMem_image_coe (h1 ▸ Set.mem_univ _)

/-- For `n ≥ 1` the Euclidean space `ℝⁿ` is dense in `Sⁿ`: the sphere compactifies it. -/
theorem denseRange_coe_onePointSphere_succ (n : ℕ) :
    DenseRange (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      ((x : OnePoint (EuclideanSpace ℝ (Fin (n + 1)))) : (onePointSphere (n + 1)).1)) :=
  denseRange_coe

/-- Removing the basepoint `∞` from `Sⁿ` leaves the Euclidean space `ℝⁿ`. -/
theorem nonempty_homeomorph_compl_infty (n : ℕ) :
    Nonempty (({(onePointSphere n).2}ᶜ : Set (onePointSphere n).1) ≃ₜ
      EuclideanSpace ℝ (Fin n)) :=
  ⟨(Homeomorph.setCongr compl_infty).trans isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm⟩

/-- `Sⁿ` is not the Euclidean space `ℝⁿ` itself: the point at infinity is really added. -/
theorem isEmpty_homeomorph_euclideanSpace (n : ℕ) :
    IsEmpty ((onePointSphere n).1 ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun e => ?_⟩
  cases n with
  | zero =>
    exact infty_ne_coe (0 : EuclideanSpace ℝ (Fin 0)) (e.injective (Subsingleton.elim _ _))
  | succ n =>
    have : CompactSpace (EuclideanSpace ℝ (Fin (n + 1))) := e.compactSpace
    exact not_compactSpace_iff.2 inferInstance this

/-- The circle `S¹` falls apart when the basepoint and one more point are removed. -/
theorem not_isPreconnected_compl_pair_one (x : (onePointSphere 1).1)
    (hx : x ≠ (onePointSphere 1).2) :
    ¬ IsPreconnected ({(onePointSphere 1).2, x}ᶜ : Set (onePointSphere 1).1) := by
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hx
  intro h
  have hp : Continuous fun b : EuclideanSpace ℝ (Fin 1) => b 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hU : IsOpen ((↑) '' {b : EuclideanSpace ℝ (Fin 1) | b 0 < a 0} :
      Set (onePointSphere 1).1) :=
    isOpenEmbedding_coe.isOpenMap _ (isOpen_lt hp continuous_const)
  have hV : IsOpen ((↑) '' {b : EuclideanSpace ℝ (Fin 1) | a 0 < b 0} :
      Set (onePointSphere 1).1) :=
    isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const hp)
  have hne : ∀ c : ℝ, c ≠ a 0 → ((EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)) :
      (onePointSphere 1).1) ∈ ({∞, (a : (onePointSphere 1).1)}ᶜ : Set (onePointSphere 1).1) := by
    intro c hc hmem
    rcases hmem with h1 | h1
    · exact coe_ne_infty _ h1
    · have h2 := congrArg (fun b : EuclideanSpace ℝ (Fin 1) => b 0) (coe_injective h1)
      exact hc (by simpa using h2)
  have hsub : ({∞, (a : (onePointSphere 1).1)}ᶜ : Set (onePointSphere 1).1) ⊆
      (↑) '' {b : EuclideanSpace ℝ (Fin 1) | b 0 < a 0} ∪
        (↑) '' {b : EuclideanSpace ℝ (Fin 1) | a 0 < b 0} := by
    intro p hp'
    induction p using OnePoint.rec with
    | infty => exact absurd (Set.mem_insert _ _) hp'
    | coe b =>
      have hba : b 0 ≠ a 0 := fun hba => hp' (Set.mem_insert_of_mem _
        (congrArg _ (by ext i; rw [Subsingleton.elim i 0, hba])))
      rcases lt_or_gt_of_ne hba with h1 | h1
      · exact Or.inl ⟨b, h1, rfl⟩
      · exact Or.inr ⟨b, h1, rfl⟩
  obtain ⟨p, -, ⟨b, hb, rfl⟩, ⟨c, hc, hbc⟩⟩ := h _ _ hU hV hsub
    ⟨_, hne (a 0 - 1) (by linarith), _, show (EuclideanSpace.single 0 (a 0 - 1) :
      EuclideanSpace ℝ (Fin 1)) 0 < a 0 by simp, rfl⟩
    ⟨_, hne (a 0 + 1) (by linarith), _, show a 0 < (EuclideanSpace.single 0 (a 0 + 1) :
      EuclideanSpace ℝ (Fin 1)) 0 by simp, rfl⟩
  rw [coe_injective hbc] at hc
  exact lt_asymm (show b 0 < a 0 from hb) hc

/-- The sphere `S²` stays connected when the basepoint and one more point are removed. -/
theorem isPreconnected_compl_pair_two (x : (onePointSphere 2).1)
    (hx : x ≠ (onePointSphere 2).2) :
    IsPreconnected ({(onePointSphere 2).2, x}ᶜ : Set (onePointSphere 2).1) := by
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hx
  have h : ({∞, (a : (onePointSphere 2).1)}ᶜ : Set (onePointSphere 2).1) =
      (↑) '' ({a}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe b => simp
  rw [h]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank a).isPreconnected.image _
    continuous_coe.continuousOn

/-- Agreement with the sphere `OnePoint.sphere n` of the symmetric spectra, the one-point
compactification of the space of the `n`-tuples of reals: the two are homeomorphic by a map that
keeps the coordinates and the basepoint. -/
theorem exists_homeomorph_onePointSphere (n : ℕ) :
    ∃ e : (onePointSphere n).1 ≃ₜ OnePoint.sphere n, e (onePointSphere n).2 = ∞ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), e ((x : OnePoint (EuclideanSpace ℝ (Fin n))) :
        (onePointSphere n).1) = ((fun i => x i : Fin n → ℝ) : OnePoint.sphere n) :=
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.onePointCongr, rfl, fun _ => rfl⟩

end EuclideanSphereSanity
