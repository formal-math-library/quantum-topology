/-
Tests for the amplitude of the connected graphs of perturbative Chern-Simons theory.
-/
import Canon.Lemmas.FurtherNotions.SelfLoops.Amplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.AnomalyConstant
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FramingValue
import Canon.StatementNotions.ConnectedAmplitude
import Canon.StatementNotions.FeynmanAmplitude.Sanity

/-!
# Tests for the amplitude of the connected graphs
-/

noncomputable section

namespace StatementNotions.ConnectedAmplitudeSanity

set_option maxSynthPendingDepth 3

open Module Jacobi Jacobi.Diagram Gauge FeynmanAmplitudeSanity
open scoped Manifold ContDiff Quaternion

/-! ### Connected trivalent graphs -/

section Graphs

/-- Example: the theta graph and the dumbbell are connected and trivalent. -/
theorem isConnectedTrivalent_two : IsConnectedTrivalent thetaGraph ∧
    IsConnectedTrivalent dumbbellGraph := by
  have hc : ∀ Γ : Fin 3 × Fin 2 → Fin 2, Γ (1, 0) = 0 → Γ (1, 1) = 1 →
      (SimpleGraph.fromRel fun v w => ∃ e, Γ (e, 0) = v ∧ Γ (e, 1) = w).Connected := by
    intro Γ h0 h1
    refine ⟨fun v w => ?_⟩
    have ha : (SimpleGraph.fromRel fun v w => ∃ e, Γ (e, 0) = v ∧ Γ (e, 1) = w).Adj 0 1 :=
      ⟨by decide, Or.inl ⟨1, h0, h1⟩⟩
    fin_cases v <;> fin_cases w
    exacts [SimpleGraph.Reachable.refl _, ha.reachable, ha.symm.reachable,
      SimpleGraph.Reachable.refl _]
  exact ⟨⟨hc _ rfl rfl, isTrivalent_two.1⟩, ⟨hc _ rfl rfl, isTrivalent_two.2⟩⟩

/-- Two theta graphs beside each other. -/
def twoThetas (h : Fin 6 × Fin 2) : Fin 4 := ![![0, 0, 0, 2, 2, 2], ![1, 1, 1, 3, 3, 3]] h.2 h.1

/-- Non-example: two theta graphs beside each other are trivalent, but not connected. -/
theorem not_isConnectedTrivalent_twoThetas : (∀ v, Nat.card {h // twoThetas h = v} = 3) ∧
    ¬ IsConnectedTrivalent twoThetas := by
  refine ⟨by simp only [Nat.card_eq_fintype_card]; decide, fun h => ?_⟩
  have he : ∀ e, twoThetas (e, 0) < 2 ↔ twoThetas (e, 1) < 2 := by decide
  have key : ∀ v w : Fin 4, (SimpleGraph.fromRel fun v w => ∃ e, twoThetas (e, 0) = v ∧
      twoThetas (e, 1) = w).Reachable v w → (v < 2 ↔ w < 2) := by
    rintro v w ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons ha _ ih =>
      obtain ⟨-, ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩⟩ := ha
      exacts [(he e).trans ih, (he e).symm.trans ih]
  exact absurd (key 0 2 (h.1.preconnected 0 2)) (by decide)

end Graphs

/-! ### The amplitude -/

section Amplitude

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x)}
  {o : _root_.Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E} {l : ℕ}

/-- Property: the amplitude of the connected graphs is determined by the connection, the metric, the
orientation and the inner product. -/
theorem isConnectedAmplitude_unique {r r' : ℝ} (h : IsConnectedAmplitude Θ g o B l r)
    (h' : IsConnectedAmplitude Θ g o B l r') : r = r' := by
  obtain ⟨J, hJ, rfl⟩ := h
  obtain ⟨J', hJ', rfl⟩ := h'
  exact congrArg _ (finsum_mem_congr rfl fun Γ hΓ => isFeynmanAmplitude_unique (hJ Γ hΓ) (hJ' Γ hΓ))

/-- Value: there is no connected graph with fewer than two loops in the sum. -/
theorem isConnectedAmplitude_of_lt_two (hl : l < 2) {r : ℝ} :
    IsConnectedAmplitude Θ g o B l r ↔ r = 0 := by
  have h0 : ∀ Γ : Fin (3 * (l - 1)) × Fin 2 → Fin (2 * (l - 1)), ¬ IsConnectedTrivalent Γ := by
    intro Γ hΓ
    obtain ⟨v⟩ := hΓ.1.nonempty
    exact absurd v.2 (by omega)
  exact ⟨fun ⟨J, _, h⟩ => by simpa [h0] using h,
    fun h => ⟨fun _ => 0, fun Γ hΓ => absurd hΓ (h0 Γ), by simpa using h⟩⟩

end Amplitude

/-! ### Framed manifolds -/

section Framed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E} {X : FramedFlatBundle 𝓘(ℝ, E) G}
  [ConnectedSpace X.manifold.carrier]
  {Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth}
  {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
    (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)}

/-- Example: around an acyclic connection on a framed manifold there is an amplitude of the
connected graphs, for every metric and every number of loops. -/
theorem existsUnique_isConnectedAmplitude (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (l : ℕ) : ∃! r, IsConnectedAmplitude Θ g X.manifold.orientation B l r := by
  have h : ∀ Γ : Fin (3 * (l - 1)) × Fin 2 → Fin (2 * (l - 1)), IsConnectedTrivalent Γ →
      ∃ r, IsFeynmanAmplitude Θ g X.manifold.orientation B Γ r := fun Γ hΓ => by
    obtain ⟨v⟩ := hΓ.1.nonempty
    exact (existsUnique_isFeynmanAmplitude hX hΘ hB (fun h => absurd v.2 (by omega)) hΓ.2).exists
  choose! J hJ using h
  exact ⟨_, ⟨J, hJ, rfl⟩, fun r hr => isConnectedAmplitude_unique hr ⟨J, hJ, rfl⟩⟩

/-- With two loops the amplitude is the contribution of order one. -/
theorem isLoopContribution_of_two (hX : Θ.1 = X.form) {r : ℝ}
    (h : IsConnectedAmplitude Θ g X.manifold.orientation B 2 r) :
    IsLoopContribution Θ g X.manifold.orientation B 1 r := by
  obtain ⟨J, hJ, -⟩ := id h
  obtain ⟨hB, hΘ, -⟩ := hJ thetaGraph isConnectedTrivalent_two.1
  exact (FurtherNotions.SelfLoops.isConnectedAmplitude_iff_isLoopContribution (l := 1) hX hΘ
    ⟨LinearMap.BilinForm.isSymm_iff.2 hB.1, hB.2⟩).1 h

/-- Value: with two loops the amplitude is `I(θ) / 432 + I(δ) / 288` for the theta graph `θ` and the
dumbbell `δ`, which have eight and twelve namings. -/
theorem amplitude_two (hX : Θ.1 = X.form) {r t d : ℝ}
    (h : IsConnectedAmplitude Θ g X.manifold.orientation B 2 r)
    (ht : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B thetaGraph t)
    (hd : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d) :
    r = t / 432 + d / 288 :=
  loopContribution_one hX (isLoopContribution_of_two hX h) ht hd

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
theorem sum_bracketConstant_sq (hB : ∀ x y, B x y = B y x) {T : Basis (Fin (finrank ℝ E)) ℝ E} :
    ∑ a, ∑ b, ∑ c, bracketConstant 𝓘(ℝ, E) G B T a b c ^ 2 =
      ∑ c, ∑ a, ∑ b, structureConstant 𝓘(ℝ, E) (G := G) B T c a b ^ 2 := by
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => congrArg (· ^ 2) (hB _ _)

/-- Value: from one metric to another the amplitude of the connected graphs with two loops changes
by the change of the gravitational Chern–Simons integral times a forty-eighth of the sum of the
squares of the structure constants. -/
theorem amplitude_two_sub (hX : Θ.1 = X.form) {T : Basis (Fin (finrank ℝ E)) ℝ E}
    (hT : ∀ a b, B (T a) (T b) = if a = b then 1 else 0) {r r' s s' : ℝ}
    (h : IsConnectedAmplitude Θ g X.manifold.orientation B 2 r)
    (h' : IsConnectedAmplitude Θ g' X.manifold.orientation B 2 r')
    (hs : Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s)
    (hs' : Manifold.IsGravitationalChernSimons X.manifold.orientation g' X.framing s') :
    r' - r = (s' - s) / 48 *
      ∑ a, ∑ b, ∑ c, bracketConstant 𝓘(ℝ, E) G B T a b c ^ 2 := by
  replace h := isLoopContribution_of_two hX h
  replace h' := isLoopContribution_of_two hX h'
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  obtain ⟨-, -, ⟨L, hL, -⟩, -⟩ := id h
  have key := AxelrodSinger.loopContribution_one_sub hT X h h' hs hs'
  rw [sum_bracketConstant_sq hL.1.1.eq]
  exact key

end Framed

/-! ### The half twisted bundle of the three-torus -/

section Torus

open HalfTwistTorus hiding R3

/-- Example: over the three-torus, for the isometries of the circle, the amplitude of the connected
graphs is zero, the Lie algebra being abelian. -/
theorem isConnectedAmplitude_halfTwistTorus (l : ℕ) {r : ℝ} :
    IsConnectedAmplitude connection (_root_.Manifold.FlatTorus.metric 3)
      (_root_.Manifold.FlatTorus.orientation 3) adInnerForm l r ↔ r = 0 := by
  have h0 : IsConnectedAmplitude connection (_root_.Manifold.FlatTorus.metric 3)
      (_root_.Manifold.FlatTorus.orientation 3) adInnerForm l 0 := by
    refine ⟨fun _ => 0, fun Γ hΓ => ?_, by simp⟩
    obtain ⟨v⟩ := hΓ.1.nonempty
    exact (isFeynmanAmplitude_halfTwistTorus (fun h => absurd v.2 (by omega)) Γ).2 rfl
  exact ⟨fun h => isConnectedAmplitude_unique h h0, fun h => h ▸ h0⟩

end Torus

/-! ### Quotients of the three-sphere -/

section Sphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- Example: over a quotient of the three-sphere, for the unit quaternions, the amplitude of the
connected graphs with two loops is not the same for all metrics. -/
theorem exists_amplitude_ne_amplitude :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1))
      (Θ : X.bundle.flatConnections (𝓡 3) (𝓡 X.dim) X.isSmooth)
      (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (B : LinearMap.BilinForm ℝ R3)
      (a a' : ℝ), IsConnectedAmplitude Θ g X.manifold.orientation B 2 a ∧
        IsConnectedAmplitude Θ g' X.manifold.orientation B 2 a' ∧ a ≠ a' := by
  obtain ⟨X, hX, hΘ, g, g', s, s', hs, hs', hne⟩ :=
    Berger.exists_flatBundle_isGravitationalChernSimons_ne
  choose a ha using fun g =>
    (existsUnique_isConnectedAmplitude (g := g) rfl hΘ Berger.bilin_props 2).exists
  obtain ⟨b, hb, hsum⟩ := Berger.exists_basis_sum_structureConstant
  refine ⟨X, _, g, g', Berger.bilin, a g, a g', ha g, ha g', fun h => hne ?_⟩
  have h1 := amplitude_two_sub rfl hb (ha g) (ha g') hs hs'
  rw [sum_bracketConstant_sq Berger.bilin_props.1.eq, hsum, h, sub_self] at h1
  linarith

/-- Example: over a quotient of the three-sphere, for the unit quaternions, the graphs with an edge
from a vertex to itself contribute to the amplitude with two loops, which is not `I(θ) / 432`. -/
theorem exists_amplitude_ne_theta :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1))
      (Θ : X.bundle.flatConnections (𝓡 3) (𝓡 X.dim) X.isSmooth)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (B : LinearMap.BilinForm ℝ R3)
      (a t : ℝ), IsConnectedAmplitude Θ g X.manifold.orientation B 2 a ∧
        IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B thetaGraph t ∧ a ≠ t / 432 := by
  obtain ⟨X, g, b, r, hX, hb, hr, hne⟩ := Berger.exists_loopContribution_ne_looplessContribution
  obtain ⟨a, ha, -⟩ := existsUnique_isConnectedAmplitude (g := g) rfl hr.1 Berger.bilin_props 2
  obtain ⟨J, hJ, -⟩ := id ha
  have ht := hJ thetaGraph isConnectedTrivalent_two.1
  have hd := hJ dumbbellGraph isConnectedTrivalent_two.2
  refine ⟨X, _, g, Berger.bilin, a, _, ha, ht, fun h => hne ?_⟩
  rw [loopContribution_one rfl hb ht hd, ← amplitude_two rfl ha ht hd, h,
    looplessContribution_one rfl hr ht hd]

end Sphere

end StatementNotions.ConnectedAmplitudeSanity

end
