/-
Tests for the Feynman amplitude of a graph in perturbative Chern-Simons theory.
-/
import Canon.Gauge.LoopContribution.Sanity
import Canon.Lemmas.Jacobi.Vacuum.Contraction
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.AmplitudeExample
import Canon.Lemmas.StatementNotions.AxelrodSinger.FeynmanAmplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalInvariance
import Canon.StatementNotions.FeynmanAmplitude

/-!
# Tests for the Feynman amplitude of a graph
-/

noncomputable section

namespace StatementNotions.FeynmanAmplitudeSanity

set_option maxSynthPendingDepth 3

open Module MeasureTheory Jacobi Jacobi.Diagram Gauge Gauge.AxelrodSinger
open StatementNotions.AxelrodSinger (forgetVertex contractLeft_map dumbbell slotsEquiv connected_two
  slotPair_dumbbell slotPair_slotPair prod_tailSlots isGraphIntegral_unique isGraphIntegral_rename)
open FurtherNotions.SelfLoops (IsLooplessContribution)
open scoped Manifold ContDiff Quaternion

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The contraction at a vertex -/

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : LinearMap.BilinForm ℝ E} {V N : ℕ} {T : Basis (Fin N) ℝ E}

/-- The element `x` of the Lie algebra in the copy of the vertex `i`. -/
def vertexElement (i : Fin V) (x : E) : ExteriorAlgebra ℝ (Fin V → E) :=
  ExteriorAlgebra.ι ℝ (Pi.single i x)

omit [FiniteDimensional ℝ E] in
theorem vertexDerivative_mul (i : Fin V) (a : Fin N) (x : E) (w : ExteriorAlgebra ℝ (Fin V → E)) :
    vertexDerivative T i a (vertexElement i x * w) =
      T.repr x a • w - vertexElement i x * vertexDerivative T i a w := by
  refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
  simp [vertexDerivative, vertexElement, ExteriorAlgebra.ι]

omit [FiniteDimensional ℝ E] in
theorem vertexDerivative_free {i : Fin V} {w : ExteriorAlgebra ℝ (Fin V → E)}
    (hw : ExteriorAlgebra.map (forgetVertex E V i) w = w) (a : Fin N) :
    vertexDerivative T i a w = 0 := by
  rw [← hw]
  refine (contractLeft_map _ _ w).trans ?_
  have h : (T.coord a ∘ₗ LinearMap.proj i) ∘ₗ forgetVertex E V i =
      (0 : (Fin V → E) →ₗ[ℝ] ℝ) := by
    ext
    simp [forgetVertex]
  rw [h]
  simp

theorem sum_bracketConstant (x y z : E) :
    ∑ a, ∑ b, ∑ c, bracketConstant I G B T a b c * (T.repr x a * T.repr y b * T.repr z c) =
      B (modelBracket I G x y) z := by
  let β : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (modelBracket I G)
    (fun x x' y => (modelBracket_linear I G x x' y 1).1)
    (fun c x y => (modelBracket_linear I G x x y c).2.1)
    (fun x y y' => (modelBracket_linear I G y y' x 1).2.2.1)
    (fun c x y => (modelBracket_linear I G y y x c).2.2.2.1)
  have h : B (β x y) z = B (β (∑ a, T.repr x a • T a) (∑ b, T.repr y b • T b))
      (∑ c, T.repr z c • T c) := by simp only [T.sum_repr]
  refine Eq.trans ?_ h.symm
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ =>
    Finset.sum_comm).trans Finset.sum_comm)).symm
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [show bracketConstant I G B T a b c = B (β (T a) (T b)) (T c) from rfl]
  ring

/-- Value: the contraction at a vertex makes of three elements `x`, `y`, `z` of its copy of the Lie
algebra and of an element `w` without this copy the multiple `-6 ⟨[x, y], z⟩` of `w`. -/
theorem vertexTrace_mul (hB : ∀ x y, B x y = B y x) (hinv : IsInvariantUnderAdjointAction I G B)
    (i : Fin V) (x y z : E) {w : ExteriorAlgebra ℝ (Fin V → E)}
    (hw : ExteriorAlgebra.map (forgetVertex E V i) w = w) :
    vertexTrace I G B T i (vertexElement i x * (vertexElement i y * (vertexElement i z * w))) =
      (-6 * B (modelBracket I G x y) z) • w := by
  have h : ∀ a b c, (vertexDerivative T i a * vertexDerivative T i b * vertexDerivative T i c)
      (vertexElement i x * (vertexElement i y * (vertexElement i z * w))) =
      (T.repr z a * T.repr y b * T.repr x c - T.repr y a * T.repr z b * T.repr x c
        - T.repr z a * T.repr x b * T.repr y c + T.repr x a * T.repr z b * T.repr y c
        + T.repr y a * T.repr x b * T.repr z c - T.repr x a * T.repr y b * T.repr z c) • w := by
    intro a b c
    simp only [Module.End.mul_apply, vertexDerivative_mul, vertexDerivative_free hw, mul_zero,
      sub_zero, map_sub, map_smul, mul_sub, mul_smul_comm]
    module
  have hs : ∀ x y z : E, ∑ a, ∑ b, ∑ c, bracketConstant I G B T a b c *
      (T.repr x a * T.repr y b * T.repr z c) = B (modelBracket I G x y) z := sum_bracketConstant
  have h1 : ∀ x y z : E, B (modelBracket I G y x) z = -B (modelBracket I G x y) z := fun x y z => by
    rw [(modelBracket_linear I G y y x 1).2.2.2.2, map_neg, LinearMap.neg_apply]
  have h2 : ∀ x y z : E, B (modelBracket I G y z) x = B (modelBracket I G x y) z := fun x y z =>
    (hB _ _).trans (bilin_modelBracket hB hinv x y z)
  have hc : ∑ a, ∑ b, ∑ c, bracketConstant I G B T a b c *
      (T.repr z a * T.repr y b * T.repr x c - T.repr y a * T.repr z b * T.repr x c
        - T.repr z a * T.repr x b * T.repr y c + T.repr x a * T.repr z b * T.repr y c
        + T.repr y a * T.repr x b * T.repr z c - T.repr x a * T.repr y b * T.repr z c) =
      -6 * B (modelBracket I G x y) z := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
    linear_combination h1 y z x + h1 z x y + h1 x y z - 2 * h2 y z x - 4 * h2 x y z
  rw [vertexTrace, Module.End.mul_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, h, map_smul,
    AlgHom.toLinearMap_apply, smul_smul, ← Finset.sum_smul]
  rw [hc]
  exact congrArg _ hw

end Trace

/-! ### The graphs with two vertices -/

section Graphs

/-- Two vertices joined by three edges. -/
def thetaGraph : Fin 3 × Fin 2 → Fin 2 := Prod.snd

/-- Two vertices joined by one edge, with an edge from each vertex to itself. -/
def dumbbellGraph (h : Fin 3 × Fin 2) : Fin 2 := ![0, h.2, 1] h.1

/-- The ends of the edges of the dumbbell as slots at the vertices. -/
def dumbbellSlots : Fin 3 × Fin 2 ≃ Fin 2 × Fin 3 where
  toFun h := (dumbbellGraph h, ![h.2.succ, 0, h.2.succ] h.1)
  invFun k := ![![(1, 0), (0, 0), (0, 1)], ![(1, 1), (2, 0), (2, 1)]] k.1 k.2
  left_inv := by decide
  right_inv := by decide

/-- The theta graph with named slots. -/
def theta : Diagram (Fin 2) Empty :=
  (slotsEquiv 2).symm ⟨(Equiv.swap 0 1).prodCongr (Equiv.refl _), by decide⟩

theorem slotPair_theta : theta.slotPair = (Equiv.swap 0 1).prodCongr (Equiv.refl _) :=
  congrArg Subtype.val ((slotsEquiv 2).apply_symm_apply _)

/-- The theta graph and the dumbbell are trivalent. -/
theorem isTrivalent_two : (∀ v, Nat.card {h // thetaGraph h = v} = 3) ∧
    ∀ v, Nat.card {h // dumbbellGraph h = v} = 3 := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- A graph on two vertices is a theta graph or a dumbbell with other names of the slots. -/
theorem exists_slotPair_two : ∀ f : Equiv.Perm (Fin 2 × Fin 3), (∀ h, f (f h) = h ∧ f h ≠ h) →
    ∃ σ : Fin 2 → Equiv.Perm (Fin 3), if ∀ h, (f h).1 ≠ h.1 then
      ∀ h, f (Equiv.prodCongrRight σ h) = Equiv.prodCongrRight σ (theta.slotPair h)
    else ∀ h, f (Equiv.prodCongrRight σ h) = Equiv.prodCongrRight σ (dumbbell.slotPair h) := by
  rw [slotPair_theta, slotPair_dumbbell]
  decide +kernel

/-- There are six theta graphs and nine dumbbells with named slots. -/
theorem sum_slotPair_two (t d : ℝ) : ∑ᶠ D : Diagram (Fin 2) Empty,
    (if ∀ h, (D.slotPair h).1 ≠ h.1 then t else d) = 6 * t + 9 * d := by
  classical
  rw [← finsum_comp_equiv (slotsEquiv 2).symm, finsum_eq_sum_of_fintype]
  have h1 : ∀ f, (if ∀ h, (((slotsEquiv 2).symm f).slotPair h).1 ≠ h.1 then t else d) =
      if ∀ h, (f.1 h).1 ≠ h.1 then t else d := fun f => by
    rw [show ((slotsEquiv 2).symm f).slotPair = f.1 from
      congrArg Subtype.val ((slotsEquiv 2).apply_symm_apply f)]
  have h2 : (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
        (∀ h, f (f h) = h ∧ f h ≠ h) ∧ ∀ h, (f h).1 ≠ h.1).card = 6 ∧
      (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
        (∀ h, f (f h) = h ∧ f h ≠ h) ∧ ¬ ∀ h, (f h).1 ≠ h.1).card = 9 := by decide +kernel
  simp only [h1]
  refine (Finset.sum_subtype (Finset.univ.filter fun f : Equiv.Perm (Fin 2 × Fin 3) =>
    ∀ h, f (f h) = h ∧ f h ≠ h) (by simp)
    fun f => if ∀ h, (f h).1 ≠ h.1 then t else d).symm.trans ?_
  rw [Finset.sum_ite, Finset.filter_filter, Finset.filter_filter, Finset.sum_const,
    Finset.sum_const, h2.1, h2.2]
  simp

end Graphs

/-! ### Other names of the vertices -/

section Names

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]

/-- The integral over the configurations with the points in another order. -/
theorem isIntegralOverConfigurations_comp [T2Space M] [CompactSpace M]
    {o : _root_.Manifold.Orientation (𝓡 3) M} {m : ℕ}
    {F : (Fin m → M) → (Fin m × Fin 3 → R3) → ℝ} {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) (π : Equiv.Perm (Fin m)) :
    IsIntegralOverConfigurations o (fun x u => F (x ∘ π) fun a => u (π a.1, a.2)) r := by
  intro ρ hρ
  obtain ⟨hi, hs⟩ := h ρ hρ
  let φ : (Fin m → R3) ≃ᵐ (Fin m → R3) :=
    MeasurableEquiv.arrowCongr' π.symm (MeasurableEquiv.refl _)
  have hφ : MeasurePreserving φ := volume_preserving_arrowCongr' π.symm
    (MeasurableEquiv.refl _) (MeasurePreserving.id _)
  have hφ' : ∀ y, φ y = y ∘ π := fun y => rfl
  have hd : ∀ c : Fin m → M, configurationChartDomain c =
      φ ⁻¹' configurationChartDomain (c ∘ π) := fun c => by
    ext y
    exact and_congr
      (π.forall_congr_right (q := fun v => y v ∈ (extChartAt (𝓡 3) (c v)).target)).symm
      (Function.Injective.of_comp_iff' (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
        π.bijective).symm
  have hw : ∀ (c : Fin m → M) y, weightedIntegrand o (fun x u => F (x ∘ π) fun a => u (π a.1, a.2))
      (fun a b => ρ a b) c y = weightedIntegrand o F (fun a b => ρ a b) (c ∘ π) (φ y) := by
    intro c y
    exact congrArg (· * _) (congrArg₂ (· * ·)
      (Equiv.prod_comp π fun v => ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v))).symm
      (Equiv.prod_comp π _).symm)
  refine ⟨fun c => ?_, (finsum_congr fun c => ?_).trans
    ((finsum_comp_equiv (Equiv.arrowCongr π.symm (Equiv.refl M))).trans hs)⟩
  · rw [hd, funext (hw c)]
    exact (hφ.integrableOn_comp_preimage φ.measurableEmbedding).2 (hi (c ∘ π))
  · rw [hd, funext (hw c)]
    exact hφ.setIntegral_preimage_emb φ.measurableEmbedding _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E} {n : ℕ}

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- The form of a graph with other names of the vertices. -/
theorem graphForm_relabel {b : Basis (Fin (finrank ℝ E)) ℝ E}
    {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}
    {D D' : Diagram (Fin (2 * n)) Empty} (π : Equiv.Perm (Fin (2 * n)))
    (hD : ∀ h, D'.slotPair (π h.1, h.2) = (π (D.slotPair h).1, (D.slotPair h).2))
    {x : Fin (2 * n) → M}
    (hL : ∀ i j, i ≠ j → ∀ (v : Fin 2 → R3 × R3) (ξ ζ : E),
      L (q (x j)) (q (x i)) (fun k => (v k).swap) ζ ξ = -L (q (x i)) (q (x j)) v ξ ζ)
    (hL' : ∀ (p : P.E) (v w : R3) (ξ ζ : E),
      L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ)
    (u : Fin (2 * n) × Fin 3 → R3) :
    graphForm I D' B b L q x (fun a t => slotVector t u a) =
      graphForm I D B b L q (x ∘ π) (fun a t => slotVector t (fun a => u (π a.1, a.2)) a) := by
  let e : Equiv.Perm (Fin (2 * n) × Fin 3) := π.prodCongr (Equiv.refl _)
  let F : Diagram (Fin (2 * n)) Empty → (Fin (2 * n) → M) → (Fin (2 * n) × Fin 3 → R3) →
      (Fin (2 * n) × Fin 3 → Fin (finrank ℝ E)) → Equiv.Perm (Fin (2 * n) × Fin 3) →
      Fin (2 * n) × Fin 3 → ℝ := fun D x u c σ h =>
    L (q (x h.1)) (q (x (D.slotPair h).1))
      ![(slotVector h.1 u (σ h), slotVector (D.slotPair h).1 u (σ h)),
        (slotVector h.1 u (σ (D.slotPair h)),
          slotVector (D.slotPair h).1 u (σ (D.slotPair h)))] (b (c h)) (b (c (D.slotPair h)))
  have hF : ∀ (D : Diagram (Fin (2 * n)) Empty) x u, graphForm I D B b L q x
      (fun a t => slotVector t u a) = ∑ c, (∏ v, structureConstant I (G := G) B b (c (v, 0))
        (c (v, 1)) (c (v, 2))) * ((2 ^ D.tailSlots.card)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (2 * n) × Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ h ∈ D.tailSlots, F D x u c σ h) := fun D x u => rfl
  have hs : ∀ (t : Fin (2 * n)) a, slotVector (π t) u (e a) =
      slotVector t (fun a => u (π a.1, a.2)) a := fun t a =>
    if_congr π.injective.eq_iff rfl rfl
  have hsym : ∀ c σ h, F D (x ∘ π) (fun a => u (π a.1, a.2)) c σ (D.slotPair h) =
      F D (x ∘ π) (fun a => u (π a.1, a.2)) c σ h := fun c σ h => by
    have hswap : ∀ (p p' : P.E) (v w : R3 × R3) (ξ ζ : E), L p p' ![w, v] ξ ζ =
        -L p p' ![v, w] ξ ζ := fun p p' v w ξ ζ => by
      rw [ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ) (L p p')]
      rfl
    simp only [F, slotPair_slotPair, Function.comp_apply]
    by_cases hv : (D.slotPair h).1 = h.1
    · rw [hv, hswap, hL', neg_neg]
    · refine (hswap _ _ _ _ _ _).trans (neg_eq_iff_eq_neg.2 ?_)
      refine Eq.trans ?_ (hL _ _ (π.injective.ne (Ne.symm hv)) _ _ _)
      exact congrArg (fun v => L (q (x (π (D.slotPair h).1))) (q (x (π h.1))) v
        (b (c (D.slotPair h))) (b (c h))) (funext fun k => by fin_cases k <;> rfl)
  have he : ∀ c σ h, F D' x u (c ∘ e.symm) (e.permCongr σ) (e h) =
      F D (x ∘ π) (fun a => u (π a.1, a.2)) c σ h := fun c σ h => by
    simp only [F, show D'.slotPair (e h) = e (D.slotPair h) from hD h, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Function.comp_apply, show ∀ a, (e a).1 = π a.1 from fun _ => rfl, hs]
  obtain ⟨β, hβ⟩ := AxelrodSinger.exists_equiv_of_slotPair D
  have hcard : D'.tailSlots.card = D.tailSlots.card := by
    have h := Jacobi.Vacuum.two_mul_card_tailSlots D
    have h' := Jacobi.Vacuum.two_mul_card_tailSlots D'
    omega
  rw [hF, hF, ← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl _))]
  refine Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) ?_ ?_
  · rw [← Equiv.prod_comp π]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hc : ∀ i, Equiv.arrowCongr e (Equiv.refl _) c (π v, i) = c (v, i) := fun i =>
      congrArg c (e.symm_apply_apply (v, i))
    rw [hc, hc, hc]
  · rw [hcard, ← Equiv.sum_comp e.permCongr]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
    rw [Equiv.Perm.sign_permCongr, prod_tailSlots β hβ (hsym c σ),
      prod_tailSlots (β.trans e) (fun k => (hD _).trans (congrArg e (hβ k))) fun h => ?_]
    · exact congrArg _ (Finset.prod_congr rfl fun k _ => he c σ _)
    · obtain ⟨h, rfl⟩ := e.surjective h
      rw [show D'.slotPair (e h) = e (D.slotPair h) from hD h]
      exact (he c σ _).trans ((hsym c σ h).trans (he c σ h).symm)

end Names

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
  {o : _root_.Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E} {n : ℕ}

/-- Property: the amplitude is determined by the connection, the metric, the orientation and the
inner product. -/
theorem isFeynmanAmplitude_unique {Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)} {r r' : ℝ}
    (h : IsFeynmanAmplitude Θ g o B Γ r) (h' : IsFeynmanAmplitude Θ g o B Γ r') : r = r' := by
  obtain ⟨hB, -, ⟨L, ρ, hL, hρ⟩, hall⟩ := h
  obtain ⟨T, hT⟩ := Gauge.AxelrodSinger.exists_bilinForm_orthonormal_basis
    (LinearMap.BilinForm.isSymm_iff.2 hB.1) hB.2.1
  have hq : ∀ x, P.proj (Function.surjInv P.surjective_proj x) = x :=
    Function.surjInv_eq P.surjective_proj
  exact (hall L ρ hL hρ T hT _ hq).unique (h'.2.2.2 L ρ hL hρ T hT _ hq)

end Amplitude

/-! ### Amplitudes on framed manifolds -/

section Framed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E} {X : FramedFlatBundle 𝓘(ℝ, E) G}
  [ConnectedSpace X.manifold.carrier]
  {Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
    (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)} {n : ℕ}

theorem exists_propagator (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B) :
    ∃ L, IsPropagatorKernel Θ g X.manifold.orientation B L ∧
      HasDiagonalValue Θ L := by
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  exact (AxelrodSinger.exists_isGraphIntegral X hB hΘ g).1

theorem propagator_antisymm (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    {L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel Θ g X.manifold.orientation B L) {p q : X.bundle.E}
    (hpq : X.bundle.proj p ≠ X.bundle.proj q) (v : Fin 2 → R3 × R3) (ξ ζ : E) :
    L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ := by
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  obtain ⟨τ, hτ, L₀, ρ, hp, heq⟩ := AxelrodSinger.exists_isPolarKernel_eq
    ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ X hΘ hL
  rw [heq p q hpq, heq q p hpq.symm]
  exact hp.antisymm p q hpq v ξ ζ

/-- The amplitude of a graph with the slots `β` is `(-36)^n` times the integral of the graph with
named slots. -/
theorem isFeynmanAmplitude_iff (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    {L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel Θ g X.manifold.orientation B L)
    (hs : HasDiagonalValue Θ L) (β : Fin (3 * n) × Fin 2 ≃ Fin (2 * n) × Fin 3)
    {D : Diagram (Fin (2 * n)) Empty} (hD : ∀ e, D.slotPair (β (e, 0)) = β (e, 1)) (r : ℝ) :
    IsFeynmanAmplitude Θ g X.manifold.orientation B (fun h => (β h).1) r ↔
      IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L (r / (-36) ^ n) := by
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  obtain ⟨τ, hτ, L₀, ρ, hp, heq⟩ := AxelrodSinger.exists_isPolarKernel_eq
    ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ X hΘ hL
  rw [← AxelrodSinger.isFeynmanAmplitude_iff hΘ hL hs hp heq β hD,
    mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (-36 : ℝ) ≠ 0))]

/-- Example: around an acyclic connection on a framed manifold every trivalent graph has an
amplitude, for every metric. -/
theorem existsUnique_isFeynmanAmplitude (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hn : n ≠ 0) {Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)}
    (hΓ : ∀ v, Nat.card {h // Γ h = v} = 3) :
    ∃! r, IsFeynmanAmplitude Θ g X.manifold.orientation B Γ r := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨β, rfl⟩ := AxelrodSinger.exists_equiv_of_card hΓ
  obtain ⟨D, hD⟩ := AxelrodSinger.exists_slotPair β
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hX
  obtain ⟨⟨L, hL, hs⟩, hex⟩ := AxelrodSinger.exists_isGraphIntegral X hB hΘ g
  obtain ⟨r, hr⟩ := hex D
  refine ⟨(-36) ^ n * r, (isFeynmanAmplitude_iff rfl hΘ hL hs β
    (AxelrodSinger.forall_endSwap_iff.1 hD) _).2 ?_, fun r' h' => ?_⟩
  · rw [mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num : (-36 : ℝ) ≠ 0))]
    exact hr L hL hs
  · exact isFeynmanAmplitude_unique h' ((isFeynmanAmplitude_iff rfl hΘ hL hs β
      (AxelrodSinger.forall_endSwap_iff.1 hD) _).2 (by
        rw [mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num : (-36 : ℝ) ≠ 0))]
        exact hr L hL hs))

/-- Property: the names of the vertices and the names and directions of the edges do not matter. -/
theorem isFeynmanAmplitude_rename (hX : Θ.1 = X.form) {Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)}
    (hΓ : ∀ v, Nat.card {h // Γ h = v} = 3) {r : ℝ}
    (h : IsFeynmanAmplitude Θ g X.manifold.orientation B Γ r) (π : Equiv.Perm (Fin (2 * n)))
    (σ : Equiv.Perm (Fin (3 * n))) (τ : Fin (3 * n) → Equiv.Perm (Fin 2)) :
    IsFeynmanAmplitude Θ g X.manifold.orientation B (fun e => π (Γ (σ e.1, τ e.1 e.2))) r := by
  obtain ⟨β, rfl⟩ := AxelrodSinger.exists_equiv_of_card hΓ
  obtain ⟨D, hD⟩ := AxelrodSinger.exists_slotPair β
  let β' := β.trans (π.prodCongr (Equiv.refl (Fin 3)))
  obtain ⟨D', hD'⟩ := AxelrodSinger.exists_slotPair β'
  obtain ⟨hB, hΘ, -⟩ := id h
  obtain ⟨L, hL, hs⟩ := exists_propagator hX hΘ
    ⟨LinearMap.BilinForm.isSymm_iff.2 hB.1, hB.2⟩ (g := g)
  refine (isFeynmanAmplitude_iff hX hΘ hL hs
    (((Equiv.prodCongrRight τ).trans (σ.prodCongr (Equiv.refl _))).trans β') (fun e =>
      (hD' (σ e, τ e 0)).trans (congrArg (fun i => β' (σ e, i))
        ((by decide : ∀ ε : Equiv.Perm (Fin 2), Equiv.swap 0 1 (ε 0) = ε 1) (τ e)))) r).2 ?_
  have hr := (isFeynmanAmplitude_iff hX hΘ hL hs β (AxelrodSinger.forall_endSwap_iff.1 hD) r).1 h
  refine ⟨hr.1, fun b hb q hq => isIntegralOverConfigurations_congr (fun x hx => funext fun u => ?_)
    (isIntegralOverConfigurations_comp (hr.2 b hb q hq) π)⟩
  refine graphForm_relabel π (fun h => ?_) (fun i j hij v ξ ζ => ?_) hs.antisymm u
  · obtain ⟨k, rfl⟩ := β.surjective h
    rw [hD]
    exact hD' k
  · exact propagator_antisymm hX hΘ hL (by rw [hq, hq]; exact hx.ne hij) v ξ ζ

/-- The Feynman amplitudes of the two graphs with two vertices in terms of graphs with named
slots. -/
theorem isGraphIntegral_two (hX : Θ.1 = X.form) (hΘ : IsAcyclic Θ)
    {L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel Θ g X.manifold.orientation B L)
    (hs : HasDiagonalValue Θ L) {t d : ℝ}
    (ht : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B thetaGraph t)
    (hd : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d)
    {D : Diagram (Fin 2) Empty} {r : ℝ}
    (hr : IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation D B L r) :
    r = if ∀ h, (D.slotPair h).1 ≠ h.1 then -t / 36 else -d / 36 := by
  have ht' := (isFeynmanAmplitude_iff (n := 1) hX hΘ hL hs (Equiv.prodComm _ _) (D := theta)
    (fun e => by rw [slotPair_theta]; rfl) t).1 ht
  have hd' := (isFeynmanAmplitude_iff (n := 1) hX hΘ hL hs dumbbellSlots (D := dumbbell)
    (fun e => by rw [slotPair_dumbbell]; revert e; decide) d).1 hd
  obtain ⟨σ, hσ⟩ := exists_slotPair_two D.slotPair ((slotsEquiv 2) D).2
  have hB := hL.1.1.eq
  have h36 : ∀ z : ℝ, z / (-36) ^ 1 = -z / 36 := fun z => by ring
  rw [h36] at ht' hd'
  split_ifs at hσ ⊢
  · exact isGraphIntegral_unique hr (isGraphIntegral_rename ht' hB hL.1.2.2 hs.antisymm σ hσ)
  · exact isGraphIntegral_unique hr (isGraphIntegral_rename hd' hB hL.1.2.2 hs.antisymm σ hσ)

/-- Value: the contribution of order one is `I(θ) / 432 + I(δ) / 288` for the theta graph `θ` and the
dumbbell `δ`. -/
theorem loopContribution_one (hX : Θ.1 = X.form) {r t d : ℝ}
    (h : IsLoopContribution Θ g X.manifold.orientation B 1 r)
    (ht : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B thetaGraph t)
    (hd : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d) :
    r = t / 432 + d / 288 := by
  obtain ⟨-, hΘ, ⟨L, hL, hs⟩, hall⟩ := h
  obtain ⟨J, hJ, rfl⟩ := hall L hL hs
  rw [show {D : Diagram (Fin (2 * 1)) Empty | D.Connected} = Set.univ from
    Set.eq_univ_of_forall connected_two, finsum_mem_univ, finsum_congr fun D =>
      isGraphIntegral_two hX hΘ hL hs ht hd (hJ D (connected_two D)),
    show namingCount 1 = 72 by decide]
  refine (congrArg (_ * ·) (sum_slotPair_two _ _)).trans ?_
  push_cast
  ring

/-- Value: the contribution of the graphs with two vertices and without an edge from a vertex to itself
is `I(θ) / 432`. -/
theorem looplessContribution_one (hX : Θ.1 = X.form) {r t d : ℝ}
    (h : IsLooplessContribution Θ g X.manifold.orientation B 1 r)
    (ht : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B thetaGraph t)
    (hd : IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d) :
    r = t / 432 := by
  obtain ⟨hB, hΘ, -⟩ := id ht
  obtain ⟨L, hL, hs⟩ := exists_propagator hX hΘ
    ⟨LinearMap.BilinForm.isSymm_iff.2 hB.1, hB.2⟩ (g := g)
  obtain ⟨J, hJ, rfl⟩ := h.2.2 L hL
  have hsum : ∑ᶠ D ∈ {D : Diagram (Fin (2 * 1)) Empty | D.Connected ∧ D.HasNoLoop}, J D =
      ∑ᶠ D : Diagram (Fin 2) Empty, if ∀ h, (D.slotPair h).1 ≠ h.1 then -t / 36 else 0 := by
    refine finsum_congr fun D => ?_
    by_cases hD : ∀ h, (D.slotPair h).1 ≠ h.1
    · have hD' : D.HasNoLoop := (Vacuum.isLoopFree_iff D).2 hD
      have := isGraphIntegral_two hX hΘ hL hs ht hd (hJ D (connected_two D) hD')
      rw [if_pos hD] at this ⊢
      simp [connected_two D, hD', this]
    · have hD' : ¬ D.HasNoLoop := fun h => hD ((Vacuum.isLoopFree_iff D).1 h)
      rw [if_neg hD]
      simp [hD']
  rw [hsum, sum_slotPair_two, show namingCount 1 = 72 by decide]
  push_cast
  ring

/-- Where the edges from a vertex to itself matter, the amplitude of the dumbbell is not zero. -/
theorem exists_dumbbell_of_ne (hX : Θ.1 = X.form)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    {a r : ℝ} (ha : IsLoopContribution Θ g X.manifold.orientation B 1 a)
    (hr : IsLooplessContribution Θ g X.manifold.orientation B 1 r) (hne : a ≠ r) :
    ∃ d, d ≠ 0 ∧ IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d ∧
      ∃ L, IsPropagatorKernel Θ g X.manifold.orientation B L ∧ HasDiagonalValue Θ L ∧
        IsGraphIntegral 𝓘(ℝ, E) X.manifold.orientation dumbbell B L (d / -36) := by
  obtain ⟨t, ht, -⟩ := existsUnique_isFeynmanAmplitude (g := g) hX hr.1 hB one_ne_zero
    (Γ := thetaGraph) isTrivalent_two.1
  obtain ⟨d, hd, -⟩ := existsUnique_isFeynmanAmplitude (g := g) hX hr.1 hB one_ne_zero
    (Γ := dumbbellGraph) isTrivalent_two.2
  obtain ⟨L, hL, hs⟩ := exists_propagator (g := g) hX hr.1 hB
  refine ⟨d, fun h => hne ?_, hd, L, hL, hs, ?_⟩
  · rw [looplessContribution_one hX hr ht hd, loopContribution_one hX ha ht hd, h, zero_div,
      add_zero]
  · simpa only [pow_one] using (isFeynmanAmplitude_iff (n := 1) hX hr.1 hL hs dumbbellSlots
      (D := dumbbell) (fun e => by rw [slotPair_dumbbell]; revert e; decide) d).1 hd

end Framed

/-! ### The half twisted bundle of the three-torus -/

section Torus

open HalfTwistTorus hiding R3

/-- Example: over the three-torus, for the isometries of the circle, the connection is acyclic and
the amplitude of every graph with a vertex is zero, the Lie algebra being abelian. -/
theorem isFeynmanAmplitude_halfTwistTorus {n : ℕ} (hn : n ≠ 0)
    (Γ : Fin (3 * n) × Fin 2 → Fin (2 * n)) {r : ℝ} :
    IsFeynmanAmplitude connection (_root_.Manifold.FlatTorus.metric 3)
      (_root_.Manifold.FlatTorus.orientation 3) adInnerForm Γ r ↔ r = 0 := by
  have h0 : IsFeynmanAmplitude connection (_root_.Manifold.FlatTorus.metric 3)
      (_root_.Manifold.FlatTorus.orientation 3) adInnerForm Γ 0 := by
    refine ⟨⟨LinearMap.BilinForm.isSymm_iff.1 adInnerForm_innerProduct.1,
      adInnerForm_innerProduct.2⟩, isAcyclic_connection, ?_,
      fun L ρ _ _ T _ q _ => isIntegralOverConfigurations_zero
      fun x u => ?_⟩
    · have : ConnectedSpace T3 := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
      obtain ⟨τ, -, hτ, -⟩ := Gauge.AxelrodSinger.exists_isFamilyData_of_framing
        (_root_.Manifold.FlatTorus.orientation 3) (f := fun _ => LinearEquiv.refl ℝ R3)
        _root_.Manifold.FlatTorus.isLocalFrameOn_torusFrame (_root_.Manifold.FlatTorus.metric 3)
        (_root_.Manifold.FlatTorus.metric 3)
      obtain ⟨L, ρ, hL, hp⟩ := Gauge.AxelrodSinger.exists_isPropagatorKernel_isPolarKernel
        adInnerForm_innerProduct isAcyclic_connection hτ
      exact ⟨L, ρ, hL, AxelrodSinger.hasSmoothPartOnDiagonal_of_isPolarKernel hp fun _ _ _ => rfl⟩
    · have hf : ∀ a b c, bracketConstant groupModel CircleFlip adInnerForm T a b c = 0 :=
        fun a b c => (congrArg (fun z : R1 × E₀ => adInnerForm z (T c))
          (HalfTwistTorus.lie_eq_zero _ _)).trans (LinearMap.map_zero₂ _ _)
      have hV : vertexTrace groupModel CircleFlip adInnerForm T (⟨0, by omega⟩ : Fin (2 * n)) =
          0 := by simp [vertexTrace, hf]
      refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
      rw [totalTrace, List.prod_eq_zero ((List.mem_ofFn' _ _).2 ⟨_, hV⟩), LinearMap.zero_apply,
        map_zero]
  exact ⟨fun h => isFeynmanAmplitude_unique h h0, fun h => h ▸ h0⟩

end Torus

/-! ### Quotients of the three-sphere -/

section Sphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- Example: over a quotient of the three-sphere, for the unit quaternions, the dumbbell, with its
edges from a vertex to itself, has an amplitude that is not zero. -/
theorem exists_amplitude_dumbbell_ne_zero :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1))
      (Θ : X.bundle.flatConnections (𝓡 3) (𝓡 X.dim) X.isSmooth)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (B : LinearMap.BilinForm ℝ R3)
      (d : ℝ), IsFeynmanAmplitude (n := 1) Θ g X.manifold.orientation B dumbbellGraph d ∧
        d ≠ 0 := by
  obtain ⟨X, g, a, r, hX, ha, hr, hne⟩ := Berger.exists_loopContribution_ne_looplessContribution
  obtain ⟨d, h0, hd, -⟩ := exists_dumbbell_of_ne rfl Berger.bilin_props ha hr hne
  exact ⟨X, _, g, Berger.bilin, d, hd, h0⟩

/-- Value: there the amplitude `d` of the dumbbell is not zero, and it is `-36` times the integral of
the dumbbell with named slots, in which every edge carries the propagator. -/
theorem exists_amplitude_dumbbell_eq :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1)) (_ : ConnectedSpace X.manifold.carrier)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (B : LinearMap.BilinForm ℝ R3)
      (d : ℝ), d ≠ 0 ∧
      IsFeynmanAmplitude (n := 1) (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B dumbbellGraph d ∧
      ∃ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
          X.manifold.orientation B L ∧
        HasDiagonalValue (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ L ∧
        IsGraphIntegral (𝓡 3) X.manifold.orientation dumbbell B L (d / -36) := by
  obtain ⟨X, g, a, r, hX, ha, hr, hne⟩ := Berger.exists_loopContribution_ne_looplessContribution
  exact ⟨X, hX, g, Berger.bilin, exists_dumbbell_of_ne rfl Berger.bilin_props ha hr hne⟩

end Sphere

end StatementNotions.FeynmanAmplitudeSanity

end
