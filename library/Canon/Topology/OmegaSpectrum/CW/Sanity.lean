import Canon.Topology.OmegaSpectrum.CW
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.OmegaStages
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SphereOmegaSpectrum
import Canon.Lemmas.FoundationalLemmas.SpectrumHardening.DisconnectedFirstComplex
import Canon.Lemmas.FoundationalLemmas.SpectrumHardening.LoopTranslation
import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph
import Canon.Topology.CWComplex.Decomposition.Sanity

/-!
# Tests for Ω-spectra of CW complexes

The sequence of one-point spaces is an Ω-spectrum of CW complexes, so is the realised stabilised
sphere spectrum, some complex of which has a homotopy group other than zero, so is the realised
cocycle spectrum of `ℤ`, whose first complex is infinite discrete, and the complexes
`K_2, K_3, …` of an Ω-spectrum form one. The open cells of each complex form a CW decomposition
in the sense of `Topology.IsCWDecomposition`, the complexes are locally connected, and the base
points are closed points. The maps
send the base points to constant loops. The path components of each complex are the elements of
the fundamental group of the next one, the component of the base point being the neutral
element; hence a complex whose successor is totally disconnected is path connected, and the
sequence that is constantly a two-point discrete space is not an Ω-spectrum.
-/

namespace Topology.CWOmegaSpectrumSanity

open Topology
open scoped Topology.Homotopy ContinuousMap unitInterval

universe u

/-! ### Examples -/

/-- The sequence of one-point spaces is an Ω-spectrum of CW complexes: the loop space of a
point is a point. -/
theorem exists_space_homeomorph_punit :
    ∃ X : CWOmegaSpectrum.{0}, ∀ n, Nonempty (X.space n ≃ₜ PUnit.{1}) := by
  have : Unique (Ω PUnit.{1} PUnit.unit) :=
    { default := Path.refl _, uniq := fun p => Subsingleton.elim _ _ }
  let e : PUnit.{1} ≃ₜ Ω PUnit.{1} PUnit.unit := Homeomorph.homeomorphOfUnique _ _
  let X : CWOmegaSpectrum.{0} :=
    { space := fun _ => PUnit.{1}, base := fun _ => PUnit.unit, map := fun _ => e,
      map_base := fun _ => Subsingleton.elim _ _,
      isWeakHomotopyEquiv_map := fun _ => e.isWeakHomotopyEquiv }
  exact ⟨X, fun _ => ⟨Homeomorph.refl PUnit.{1}⟩⟩

/-- An Ω-spectrum of CW complexes need not be weakly trivial: in the realised stabilised sphere
spectrum some `π_n (K_n)` is not trivial and some complex is not contractible. -/
theorem exists_nontrivial_homotopyGroup :
    ∃ X : CWOmegaSpectrum.{0}, (∃ n : ℕ+, Nontrivial (π_ n (X.space n) (X.base n))) ∧
      ∃ n : ℕ+, ¬ContractibleSpace (X.space n) :=
  ⟨FoundationalLemmas.OmegaExamples.sphereOmegaSpectrum,
    FoundationalLemmas.OmegaExamples.exists_nontrivial_homotopyGroup,
    FoundationalLemmas.OmegaExamples.exists_not_contractibleSpace⟩

/-- An Ω-spectrum of CW complexes can begin with the discrete complex of the integers: the
realised cocycle spectrum of `ℤ`. -/
theorem exists_discrete_one :
    ∃ X : CWOmegaSpectrum.{0}, DiscreteTopology (X.space 1) ∧ Nonempty (ℤ ≃ X.space 1) :=
  FoundationalLemmas.SpectrumHardening.exists_cwOmegaSpectrum_discrete_one ℤ

/-- No connectivity is part of the notion: the first complex need not be path connected. -/
theorem exists_not_joined :
    ∃ (X : CWOmegaSpectrum.{0}) (x : X.space 1), ¬Joined x (X.base 1) :=
  FoundationalLemmas.SpectrumHardening.exists_cwOmegaSpectrum_one_not_joined

/-- The complexes `K_2, K_3, K_4, …` of an Ω-spectrum of CW complexes form an Ω-spectrum of CW
complexes. -/
theorem exists_shift (X : CWOmegaSpectrum.{u}) :
    ∃ Y : CWOmegaSpectrum.{u}, ∀ n, Nonempty (Y.space n ≃ₜ X.space (n + 1)) :=
  ⟨{ space := fun n => X.space (n + 1), base := fun n => X.base (n + 1),
      map := fun n => X.map (n + 1), map_base := fun n => X.map_base (n + 1),
      isWeakHomotopyEquiv_map := fun n => X.isWeakHomotopyEquiv_map (n + 1) },
    fun _ => ⟨Homeomorph.refl _⟩⟩

/-! ### The complexes -/

/-- The open cells of each complex of an Ω-spectrum of CW complexes form a CW decomposition of
it, the dimension of a cell being its index. -/
theorem isCWDecomposition_openCell (X : CWOmegaSpectrum.{u}) (n : ℕ+) :
    IsCWDecomposition
      (fun c : Σ k, RelCWComplex.cell (Set.univ : Set (X.space n)) k =>
        RelCWComplex.openCell c.1 c.2)
      fun c => c.1 :=
  IsCWDecomposition.Sanity.of_cwComplex

open Set Metric in
/-- Each complex of an Ω-spectrum of CW complexes is locally connected: its topology is that of
the closed cells, which are images of balls. -/
theorem locallyConnectedSpace (X : CWOmegaSpectrum.{0}) (n : ℕ+) :
    LocallyConnectedSpace (X.space n) := by
  refine locallyConnectedSpace_iff_connectedComponentIn_open.2 fun U hU y _ => ?_
  rw [← isClosed_compl_iff, CWComplex.closed (univ : Set (X.space n)) _ (subset_univ _)]
  intro k j
  let r : (Fin k → ℝ) → Fin k → ℝ := fun v i => max (-1) (min 1 (v i))
  have hr : ∀ v, r v ∈ closedBall (0 : Fin k → ℝ) 1 := fun v => by
    simp [r, pi_norm_le_iff_of_nonneg, abs_le]
  let g : (Fin k → ℝ) → X.space n := fun v =>
    RelCWComplex.map (C := (univ : Set (X.space n))) k j (r v)
  have hg : Continuous g :=
    (RelCWComplex.continuousOn (C := (univ : Set (X.space n))) k j).comp_continuous
      (by fun_prop) hr
  have ho : IsOpen (g ⁻¹' connectedComponentIn U y) := by
    rw [hg.continuousOn.preimage_connectedComponentIn]
    exact isOpen_biUnion fun x _ => (hU.preimage hg).connectedComponentIn
  have h : (connectedComponentIn U y)ᶜ ∩ RelCWComplex.closedCell k j =
      g '' (closedBall 0 1 ∩ g ⁻¹' (connectedComponentIn U y)ᶜ) := by
    have he : EqOn g (RelCWComplex.map (C := (univ : Set (X.space n))) k j) (closedBall 0 1) :=
        fun v hv => by
      simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs,
        abs_le] at hv
      show RelCWComplex.map (C := (univ : Set (X.space n))) k j (r v) = _
      rw [show r v = v from funext fun i => by simp [r, hv i]]
    rw [inter_comm, image_inter_preimage, he.image_eq]
    rfl
  rw [h]
  exact (((isCompact_closedBall (0 : Fin k → ℝ) 1).inter_right ho.isClosed_compl).image hg).isClosed

/-- The base point of each complex of an Ω-spectrum of CW complexes is a closed point. -/
theorem isClosed_singleton_base (X : CWOmegaSpectrum.{u}) (n : ℕ+) :
    IsClosed ({X.base n} : Set (X.space n)) :=
  isClosed_singleton

/-! ### Path components and loops -/

/-- The loop that corresponds to the base point of `K_n` stays at the base point of
`K_{n+1}`. -/
theorem map_base_apply (X : CWOmegaSpectrum.{u}) (n : ℕ+) (t : I) :
    X.map n (X.base n) t = X.base (n + 1) := by
  rw [X.map_base n]
  rfl

/-- The bijection between the path components of the complex `K_n` of an Ω-spectrum of CW
complexes and the elements of the fundamental group of `K_{n+1}` at its base point: a path
component of `K_n` goes to a path component of the loop space of `K_{n+1}`, which is a homotopy
class of loops. -/
noncomputable def componentsEquiv (X : CWOmegaSpectrum.{u}) (n : ℕ+) :
    ZerothHomotopy (X.space n) ≃ FundamentalGroup (X.space (n + 1)) (X.base (n + 1)) :=
  (X.isWeakHomotopyEquiv_map n).zerothHomotopyEquiv.trans
    (Path.zerothHomotopyEquivFundamentalGroup _)

/-- The path component of the base point of `K_n` corresponds to the neutral element of the
fundamental group of `K_{n+1}`. -/
theorem componentsEquiv_mk_base (X : CWOmegaSpectrum.{u}) (n : ℕ+) :
    componentsEquiv X n (ZerothHomotopy.mk (X.base n)) = 1 :=
  congrArg (fun γ : Ω (X.space (n + 1)) (X.base (n + 1)) =>
    Path.zerothHomotopyEquivFundamentalGroup _ (ZerothHomotopy.mk γ)) (X.map_base n)

/-- The complex `K_n` of an Ω-spectrum of CW complexes is path connected exactly when the
fundamental group of `K_{n+1}` at its base point is trivial. -/
theorem pathConnectedSpace_iff_subsingleton_fundamentalGroup (X : CWOmegaSpectrum.{u})
    (n : ℕ+) :
    PathConnectedSpace (X.space n) ↔
      Subsingleton (FundamentalGroup (X.space (n + 1)) (X.base (n + 1))) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  constructor
  · rintro ⟨-, h⟩
    exact (componentsEquiv X n).symm.subsingleton
  · intro h
    exact ⟨⟨ZerothHomotopy.mk (X.base n)⟩, (componentsEquiv X n).subsingleton⟩

/-- If the complex `K_{n+1}` of an Ω-spectrum of CW complexes is totally disconnected, then
`K_n` is path connected: the loop space of `K_{n+1}` is a point. -/
theorem pathConnectedSpace_of_totallyDisconnectedSpace (X : CWOmegaSpectrum.{u}) (n : ℕ+)
    [TotallyDisconnectedSpace (X.space (n + 1))] : PathConnectedSpace (X.space n) := by
  rw [pathConnectedSpace_iff_subsingleton_fundamentalGroup]
  exact (Path.zerothHomotopyEquivFundamentalGroup (X.base (n + 1))).symm.subsingleton

/-- If the complex `K_{n+1}` of an Ω-spectrum of CW complexes is a point, every homotopy group of
`K_n` is trivial, at every base point: the maps are weak homotopy equivalences, and a bijection
of path components would not be enough. -/
theorem subsingleton_homotopyGroup_of_subsingleton (X : CWOmegaSpectrum.{0}) (n : ℕ+)
    [Subsingleton (X.space (n + 1))] (m : ℕ) (x : X.space n) :
    Subsingleton (π_ m (X.space n) x) := by
  have : Subsingleton (Ω (X.space (n + 1)) (X.base (n + 1))) :=
    ⟨fun _ _ => Path.ext (funext fun _ => Subsingleton.elim _ _)⟩
  have : Subsingleton (π_ m (Ω (X.space (n + 1)) (X.base (n + 1))) (X.map n x)) :=
    ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin m) _)
      (s₂ := GenLoop.Homotopic.setoid (Fin m) _) a b fun _ _ =>
        congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)⟩
  exact ((X.isWeakHomotopyEquiv_map n).2 m x).1.subsingleton

/-- The homotopy groups shift by one: `π_m (K_n)` corresponds to `π_{m+1} (K_{n+1})`, at the base
points, for every `m`. -/
theorem nonempty_homotopyGroup_equiv (X : CWOmegaSpectrum.{0}) (n : ℕ+) (m : ℕ) :
    Nonempty (π_ m (X.space n) (X.base n) ≃ π_ (m + 1) (X.space (n + 1)) (X.base (n + 1))) := by
  have h : Nonempty (π_ m (X.space n) (X.base n) ≃
      π_ m (Ω (X.space (n + 1)) (X.base (n + 1))) (X.map n (X.base n))) :=
    ⟨Equiv.ofBijective _ ((X.isWeakHomotopyEquiv_map n).2 m (X.base n))⟩
  rw [X.map_base n] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans (FoundationalLemmas.EilenbergMacLaneSpectrum.cubesOfLoops _ m)⟩

/-- A point lies in the path component of the base point exactly when its loop lies in the path
component of the constant loop. -/
theorem joined_map_refl_iff (X : CWOmegaSpectrum.{0}) (n : ℕ+) (x : X.space n) :
    Joined (X.map n x) (Path.refl (X.base (n + 1))) ↔ Joined x (X.base n) :=
  ⟨fun h => by_contra fun hx =>
      FoundationalLemmas.SpectrumHardening.not_joined_map_refl X hx h,
    fun h => X.map_base n ▸ h.map (X.map n).continuous⟩

/-- `π_m (K_n)` at any point corresponds to `π_{m+1} (K_{n+1})` at the base point: the maps are
weak homotopy equivalences at every point, and not only at the base points. -/
theorem nonempty_homotopyGroup_equiv_of_point (X : CWOmegaSpectrum.{0}) (n : ℕ+) (m : ℕ)
    (a : X.space n) :
    Nonempty (π_ m (X.space n) a ≃ π_ (m + 1) (X.space (n + 1)) (X.base (n + 1))) :=
  FoundationalLemmas.SpectrumHardening.nonempty_homotopyGroup_equiv_of_point X n m a

/-! ### A sequence that is not an Ω-spectrum -/

/-- The sequence that is constantly a two-point discrete space is not an Ω-spectrum of CW
complexes, whatever the base points and the maps: the loop space of a discrete space is a
point, and a two-point discrete space is not path connected. -/
theorem not_forall_space_homeomorph_bool (X : CWOmegaSpectrum.{0}) :
    ¬∀ n, Nonempty (X.space n ≃ₜ Bool) := by
  intro h
  have : TotallyDisconnectedSpace (X.space (1 + 1)) := (h 2).some.symm.totallyDisconnectedSpace
  have := pathConnectedSpace_of_totallyDisconnectedSpace X 1
  obtain ⟨p⟩ := PathConnectedSpace.joined ((h 1).some.symm true) ((h 1).some.symm false)
  have hr : (Set.range (p.map (h 1).some.continuous)).Subsingleton :=
    (isPreconnected_range (p.map (h 1).some.continuous).continuous).subsingleton
  simpa using hr ⟨0, rfl⟩ ⟨1, rfl⟩

end Topology.CWOmegaSpectrumSanity
