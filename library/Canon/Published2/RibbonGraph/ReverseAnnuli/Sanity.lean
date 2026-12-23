/-
Tests of the reversal of annuli of a coloured ribbon graph.
-/
import Canon.Published2.RibbonGraph.ReverseAnnuli
import Canon.Lemmas.Links2.RibbonGraph.FramedLink
import Canon.Lemmas.Links2.RibbonGraph.RoundDirections
import Canon.Lemmas.Links2.RibbonGraph.TwoCircles
import Canon.Lemmas.RibbonGraph.Dumbbell
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.RoundSphere
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.SphereGraph

/-!
# Tests of the reversal of annuli

* The great circle of the 3-sphere becomes the same circle run the other way, and this is another
  ribbon graph.
* Of two parallel circles either one can be reversed alone, also when they have the same colour.  A
  ribbon between two coupons is not reversed.
* The points, the coupons and the annuli stay; without annuli nothing is reversed; two reversals
  reverse the annuli that exactly one of them reverses.
* Diffeomorphisms that preserve the orientation carry the reversed graph to the reversed image.
* The meridians of a reversed annulus are those of the annulus, run backwards.
-/

namespace Published2.RibbonGraph

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold symmDiff

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- In a drawing the directions of the annuli in `S` are exchanged, and no others. -/
theorem reverseAnnuli_graph (P : InManifold.Drawing C o) (S : Set (Set M))
    {t : Fin P.diagram.graph.ribbons → Bool}
    (ht : ∀ r, t r = true ↔ P.diagram.graph.annular r = true ∧ P.edge r ∈ S) :
    reverseAnnuli S P.graph = (turnDrawing P t fun r hr => ((ht r).1 hr).1).graph :=
  InManifold.ext rfl (strands_turnDrawing P S ht).symm
    (coupons_turnDrawing P fun r hr => ((ht r).1 hr).1).symm

/-- **The round circle runs the other way** when it is reversed: the great circle of the 3-sphere,
run counterclockwise, becomes the great circle run clockwise. -/
theorem reverseAnnuli_roundGraph (X : C) (d : Bool) :
    reverseAnnuli {Sphere3.greatCircle} (roundGraph X d) = roundGraph X !d := by
  have he : (roundDrawing X d).edge (0 : Fin 1) = Sphere3.greatCircle :=
    ((isEdge_roundGraph_iff X d).1 ((roundDrawing X d).isEdge (0 : Fin 1))).1
  refine (reverseAnnuli_graph (roundDrawing X d) {Sphere3.greatCircle} (t := fun _ => true)
    fun r => ?_).trans ?_
  · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨fun _ => ⟨rfl, he⟩, fun _ => rfl⟩
  have h : ∀ d, (roundGraph X d).coupons = ∅ := fun d =>
    eq_empty_iff_forall_notMem.2 fun _ ⟨_, ⟨c, _⟩, _⟩ => c.elim0
  refine InManifold.ext rfl ?_ ((coupons_turnDrawing _ _).trans ((h d).trans (h !d).symm))
  cases d <;> rfl

/-- The round circle run the other way is another ribbon graph. -/
theorem reverseAnnuli_roundGraph_ne (X : C) (d : Bool) :
    reverseAnnuli {Sphere3.greatCircle} (roundGraph X d) ≠ roundGraph X d := by
  obtain ⟨x, τ, n, -, h, h'⟩ := exists_mem_strands_roundGraph X d
  rw [reverseAnnuli_roundGraph]
  exact ne_of_neg_mem_strands h h'

/-- **One of two circles is reversed**: of a lower and an upper circle only the lower one runs the
other way when it is chosen, also if both have the same colour `X = Y`. -/
theorem reverseAnnuli_twoCircles (X Y : C) (d e : Bool) :
    reverseAnnuli {(twoCirclesDrawing X Y d e).edge (0 : Fin 2)} (twoCirclesDrawing X Y d e).graph =
      (twoCirclesDrawing X Y (!d) e).graph := by
  refine (reverseAnnuli_graph (twoCirclesDrawing X Y d e) _
    (t := (![true, false] : Fin 2 → Bool)) fun r : Fin 2 => ?_).trans ?_
  · fin_cases r
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · refine ⟨fun h => absurd h Bool.false_ne_true, fun h => ?_⟩
      have hmem := chart_strand_mem_edge (twoCirclesDrawing X Y d e) (1 : Fin 2) (s := 0)
        ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : Fin 2) = 0 := (twoCirclesDrawing X Y d e).eq_of_mem_edge hmem
        ((show (twoCirclesDrawing X Y d e).edge (1 : Fin 2) = _ from h.2) ▸ hmem)
      exact absurd h1 one_ne_zero
  have h : ∀ d, (twoCirclesDrawing X Y d e).graph.coupons = ∅ := fun d =>
    eq_empty_iff_forall_notMem.2 fun _ ⟨_, ⟨c, _⟩, _⟩ => c.elim0
  refine InManifold.ext rfl ?_ ((coupons_turnDrawing _ _).trans ((h d).trans (h !d).symm))
  ext z
  rw [InManifold.Drawing.mem_strands_graph_iff, InManifold.Drawing.mem_strands_graph_iff]
  refine exists_congr fun r : Fin 2 => ?_
  fin_cases r
  · cases d <;> rfl
  · cases e <;> rfl

/-- **What one reversal does.**  When the annulus `K` is reversed, the tangent vectors at the points
of `K` change their sign, those at the other points stay, and so do all framing vectors and
colours. -/
theorem mem_strands_reverseAnnuli_singleton {T : InManifold C o} {K : Set M} (hK : K ∈ annuli T)
    {x : M} {τ n : TangentSpace I x} {X : C} :
    (x ∈ K → ((⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
        (reverseAnnuli {K} T).strands ↔
      (⟨x, -τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)) ∧
    (x ∉ K → ((⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
        (reverseAnnuli {K} T).strands ↔
      (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)) := by
  refine ⟨fun hx => mem_image_reverse_of_mem ((mem_sUnion_annuli_iff hK hx).2 (mem_singleton K)),
    fun hx => mem_image_reverse_of_notMem ?_⟩
  rintro ⟨_, ⟨-, rfl⟩, h⟩
  exact hx h

/-- The vectors `ν` and `μ` **trivialise the normal bundle** of a ribbon of `T` at the point `x`:
`ν` is a framing vector, and the direction of the ribbon, `ν` and `μ` form a positive frame. -/
def IsNormalFrame (T : InManifold C o) (x : M) (ν μ : TangentSpace I x) : Prop :=
  ∃ (τ : TangentSpace I x) (X : C) (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (h : 3 = Module.finrank ℝ E),
    (⟨x, τ, ν, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands ∧
      ⇑b = ![τ, ν, μ] ∧ (b.reindex (finCongr h)).orientation = o.toFun x

/-- **The second normal vector changes its sign** along a reversed annulus: the first vector of a
trivialisation of the normal bundle stays, and the second one becomes its negative. -/
theorem isNormalFrame_reverseAnnuli_iff {T : InManifold C o} {K : Set M} (hK : K ∈ annuli T) {x : M}
    (hx : x ∈ K) {ν μ : TangentSpace I x} :
    IsNormalFrame (reverseAnnuli {K} T) x ν μ ↔ IsNormalFrame T x ν (-μ) := by
  -- a frame stays positive when its first and its last vector are turned round
  have key : ∀ {τ ν μ : TangentSpace I x} (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
      (h : 3 = Module.finrank ℝ E), ⇑b = ![τ, ν, μ] →
      (b.reindex (finCongr h)).orientation = o.toFun x →
      ∃ b' : Module.Basis (Fin 3) ℝ (TangentSpace I x), ⇑b' = ![-τ, ν, -μ] ∧
        (b'.reindex (finCongr h)).orientation = o.toFun x := by
    intro τ ν μ b h hb ho
    refine ⟨b.unitsSMul ![-1, 1, -1], ?_, ?_⟩
    · ext i
      rw [Module.Basis.unitsSMul_apply, hb]
      fin_cases i <;> simp [Units.smul_def]
    · rw [Module.Basis.orientation_reindex, Module.Basis.orientation_unitsSMul, ← ho,
        Module.Basis.orientation_reindex]
      simp [Fin.prod_univ_three]
  constructor
  · rintro ⟨τ, X, b, h, hz, hb, ho⟩
    obtain ⟨b', hb', ho'⟩ := key b h hb ho
    exact ⟨-τ, X, b', h, ((mem_strands_reverseAnnuli_singleton hK).1 hx).1 hz, hb', ho'⟩
  · rintro ⟨τ, X, b, h, hz, hb, ho⟩
    obtain ⟨b', hb', ho'⟩ := key b h hb ho
    refine ⟨-τ, X, b', h, ((mem_strands_reverseAnnuli_singleton hK).1 hx).2 ?_, ?_, ho'⟩
    · exact (neg_neg τ).symm ▸ hz
    · rw [hb', neg_neg]

/-- A drawing without annuli stays as it is. -/
theorem reverseAnnuli_graph_eq_self (P : InManifold.Drawing C o) (S : Set (Set M))
    (h : ∀ r, P.diagram.graph.annular r = false) : reverseAnnuli S P.graph = P.graph := by
  refine InManifold.ext rfl (.trans (image_congr fun z hz => if_neg ?_) (image_id _)) rfl
  rintro ⟨_, ⟨hK, -⟩, -⟩
  obtain ⟨r, hr, -⟩ := (mem_annuli_graph_iff P).1 hK
  exact Bool.false_ne_true ((h r).symm.trans hr)

/-- **A ribbon between two coupons is not reversed.** -/
theorem reverseAnnuli_dumbbell (S : Set (Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (ε : Bool) (col : (dumbbellGraph ε).Colouring C) :
    reverseAnnuli S (sphereGraph (Diagram.dumbbell rfl rfl ε col)) =
      sphereGraph (Diagram.dumbbell rfl rfl ε col) :=
  reverseAnnuli_graph_eq_self _ S fun _ => rfl

/-- The points of the graph stay, and so do its coupons. -/
theorem support_reverseAnnuli (S : Set (Set M)) (T : InManifold C o) :
    (reverseAnnuli S T).support = T.support ∧ (reverseAnnuli S T).coupons = T.coupons :=
  ⟨by rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier]; rfl, rfl⟩

/-- The annuli stay annuli. -/
theorem annuli_reverseAnnuli (S : Set (Set M)) (T : InManifold C o) :
    annuli (reverseAnnuli S T) = annuli T := by
  classical
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact congrArg annuli (InManifold.ext rfl (image_empty _) rfl)
  rw [reverseAnnuli_graph P S (t := fun r => decide (P.diagram.graph.annular r = true ∧
    P.edge r ∈ S)) fun r => decide_eq_true_iff]
  ext K
  rw [mem_annuli_graph_iff, mem_annuli_graph_iff]
  rfl

/-- Without annuli nothing is reversed. -/
theorem reverseAnnuli_empty (T : InManifold C o) : reverseAnnuli ∅ T = T :=
  InManifold.ext rfl (.trans (image_congr fun _ _ => if_neg fun ⟨_, h, _⟩ => h.2) (image_id _)) rfl

/-- **Two reversals, one after the other**, reverse the annuli that exactly one of them reverses. -/
theorem reverseAnnuli_reverseAnnuli (S S' : Set (Set M)) (T : InManifold C o) :
    reverseAnnuli S (reverseAnnuli S' T) = reverseAnnuli (S ∆ S') T := by
  have h0 := annuli_reverseAnnuli S' T
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact InManifold.ext rfl (by simp only [reverseAnnuli, InManifold.void, image_empty]) rfl
  refine InManifold.ext rfl ((image_image _ _ _).trans (image_congr fun z hz => ?_)) rfl
  rw [h0]
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
  have h1 := chart_strand_mem_iff P S r hs
  have h2 := chart_strand_mem_iff P S' r hs
  have h3 := chart_strand_mem_iff P (S ∆ S') r hs
  rw [mem_symmDiff] at h3
  by_cases hS' : P.chart (P.diagram.strand r s) ∈ ⋃₀ (annuli P.graph ∩ S')
  · rw [if_pos hS']
    by_cases hS : P.chart (P.diagram.strand r s) ∈ ⋃₀ (annuli P.graph ∩ S)
    · rw [if_pos hS, if_neg (by tauto)]
      exact sigma_tangent_ext rfl (Prod.ext (neg_neg _) rfl)
    · rw [if_neg hS, if_pos (by tauto)]
  · rw [if_neg hS']
    by_cases hS : P.chart (P.diagram.strand r s) ∈ ⋃₀ (annuli P.graph ∩ S)
    · rw [if_pos hS, if_pos (by tauto)]
    · rw [if_neg hS, if_neg (by tauto)]

/-- **Reversing twice gives the graph back.** -/
theorem reverseAnnuli_reverseAnnuli_self (S : Set (Set M)) (T : InManifold C o) :
    reverseAnnuli S (reverseAnnuli S T) = T := by
  rw [reverseAnnuli_reverseAnnuli, symmDiff_self]
  exact reverseAnnuli_empty T

/-- Orientation-preserving diffeomorphisms carry the reversed graph to the reversed image. -/
theorem reverseAnnuli_mapDiffeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (S : Set (Set M)) (T : InManifold C o)
    (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    reverseAnnuli (image ψ '' S) (T.mapDiffeomorph ψ hψ) =
      (reverseAnnuli S T).mapDiffeomorph ψ hψ := by
  classical
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact InManifold.ext rfl (by simp only [reverseAnnuli, InManifold.mapDiffeomorph,
      InManifold.void, image_empty]) rfl
  have ht : ∀ r, decide (P.diagram.graph.annular r = true ∧ P.edge r ∈ S) = true ↔
      P.diagram.graph.annular r = true ∧ P.edge r ∈ S := fun _ => decide_eq_true_iff
  have he : ∀ r, (P.mapDiffeomorph ψ hψ).edge r = ψ '' P.edge r := fun r =>
    (image_image ψ P.chart _).symm
  have hmem : ∀ r, (P.mapDiffeomorph ψ hψ).edge r ∈ image ψ '' S ↔ P.edge r ∈ S := fun r => by
    rw [he]
    exact ψ.injective.image_injective.mem_set_image
  rw [← P.mapDiffeomorph_graph, reverseAnnuli_graph (P.mapDiffeomorph ψ hψ) _ fun r =>
    (ht r).trans (and_congr_right fun _ => (hmem r).symm), reverseAnnuli_graph P S ht,
    ← InManifold.Drawing.mapDiffeomorph_graph]
  rfl

/-- **The meridians of a reversed annulus are reversed**: a meridian of a reversed annulus, run
backwards, is a meridian of this annulus in the reversed graph. -/
theorem exists_isMeridian_reverseAnnuli {S : Set (Set M)} {T : InManifold C o} {K : Set M}
    (hK : K ∈ annuli T) (hS : K ∈ S) {μ : C(Circle, ↥(T.support)ᶜ)} (hμ : T.IsMeridian K μ) :
    ∃ μ' : C(Circle, ↥((reverseAnnuli S T).support)ᶜ), (∀ z, (μ' z : M) = μ z⁻¹) ∧
      (reverseAnnuli S T).IsMeridian K μ' := by
  have hsupp := (support_reverseAnnuli S T).1
  have hmem : ∀ z : Circle, (μ z⁻¹ : M) ∈ ((reverseAnnuli S T).support)ᶜ := fun z h =>
    (μ z⁻¹).2 ((Set.ext_iff.1 hsupp _).1 h)
  have hcont : Continuous fun z : Circle => (μ z⁻¹ : M) := by fun_prop
  refine ⟨⟨fun z => ⟨μ z⁻¹, hmem z⟩, hcont.subtype_mk _⟩, fun _ => rfl, ?_⟩
  obtain ⟨N, β, hN, hdisc, hβ, hinj, hor, hmeet, ⟨X, a, ν, hX, h0, ha, hz⟩, hbd⟩ := hμ
  let R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => 0 + frameMap (1, 0, 0) (0, -1, 0) (0, 0, -1) q
  have hR : ∀ q, R q = (q.1, -q.2.1, -q.2.2) := fun q => by simp [R, frameMap_apply]
  have hRd : ContDiff ℝ ∞ R := contDiff_const.add (ContinuousLinearMap.contDiff _)
  have hR0 : R 0 = 0 := by simp [hR]
  have hNR : IsOpen (R ⁻¹' N) := hN.preimage hRd.continuous
  have hβat : ∀ p ∈ R ⁻¹' N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β (R p) := fun p hp =>
    (hβ.contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨R ⁻¹' N, β ∘ R, hNR, fun w hw => ?_, hβ.comp hRd.contMDiff.contMDiffOn fun _ h => h,
    fun p hp q hq h => ?_, fun p hp => ?_, fun w hw h => ?_, ?_, fun z => ?_⟩
  · have h := hdisc (starRingEnd ℂ w) (by simpa using hw)
    show R (w.re, w.im, 0) ∈ N
    rw [hR]
    simpa using h
  · have h' := hinj hp hq h
    rw [hR, hR] at h'
    simpa [Prod.ext_iff] using h'
  · exact (hor _ hp).comp (preservesAt_add_frameMap 0 (by simp [det3]) p) (hβat p hp)
      (hRd.contMDiff.mdifferentiable (by simp) p)
  · have h' := hmeet (starRingEnd ℂ w) (by simpa using hw) ((Set.ext_iff.1 hsupp _).1 (by
      have h1 : (β ∘ R) (w.re, w.im, 0) ∈ (reverseAnnuli S T).support := h
      rw [Function.comp_apply, hR] at h1
      simpa using h1))
    simpa using h'
  · have hedge : (reverseAnnuli S T).IsEdge K X := by
      classical
      obtain ⟨P, ρ, rfl, h1, h2⟩ := hX
      have ht : ∀ r, decide (P.diagram.graph.annular r = true ∧ P.edge r ∈ S) = true ↔
          P.diagram.graph.annular r = true ∧ P.edge r ∈ S := fun _ => decide_eq_true_iff
      exact ⟨turnDrawing P _ fun r hr => ((ht r).1 hr).1, ρ, (reverseAnnuli_graph P S ht).symm, h1,
        h2⟩
    have hRf : HasFDerivAt R (frameMap (1, 0, 0) (0, -1, 0) (0, 0, -1)) 0 :=
      (ContinuousLinearMap.hasFDerivAt _).const_add 0
    have hβ0 : (β ∘ R) 0 = β 0 := congrArg β hR0
    refine ⟨X, (-a.1, a.2.1, a.2.2), (ν : E), hedge, hβ0 ▸ h0, ha, _, hz,
      (if_pos ⟨K, ⟨hK, hS⟩, h0⟩).trans (sigma_tangent_ext hβ0.symm (Prod.ext ?_ rfl))⟩
    refine Eq.trans ?_ (mfderiv_comp_apply_of_eq hR0 (hR0 ▸ hβat 0 ?_) hRf.differentiableAt _).symm
    · have ha' : frameMap (1, 0, 0) (0, -1, 0) (0, 0, -1) (-a.1, a.2.1, a.2.2) = -a := by
        simp [frameMap_apply, Prod.ext_iff]
      rw [hRf.fderiv, ha']
      exact (map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0) a).symm
    · show R 0 ∈ N
      rw [hR0]
      exact hdisc 0 (by simp)
  · rw [Function.comp_apply, hR]
    have h := hbd z⁻¹
    simpa using h

section FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {o : Manifold.Orientation 𝓘(ℝ, F) F} {T : InManifold C o} {c : F → C}

/-- **Framed links.**  If a ribbon graph of space is the framed link `L` with the colours `c`, then
the ribbon graph with some annuli reversed is the framed link with the same components reversed, as
in `Published3.FramedLink.reorient`. -/
theorem isFramedLink_reverseAnnuli {L : Knot.FramedLink F n}
    (h : Published3.RibbonGraph.IsFramedLink T (unnumbered L) c) (ε : Fin n → Bool) :
    Published3.RibbonGraph.IsFramedLink
      (reverseAnnuli {K | ∃ i, ε i = true ∧ range (L.toFun i) = K} T)
      (unnumbered (Published3.FramedLink.reorient L ε)) c := by
  set S : Set (Set F) := {K | ∃ i, ε i = true ∧ range (L.toFun i) = K} with hS
  have hmem : ∀ {i x}, x ∈ range (L.toFun i) → (x ∈ ⋃₀ (annuli T ∩ S) ↔ ε i = true) := by
    rintro i _ ⟨t, rfl⟩
    rw [annuli_eq_of_isFramedLink h]
    constructor
    · rintro ⟨_, ⟨-, j, hj, rfl⟩, s, hs⟩
      exact (L.toLink.injective hs).1 ▸ hj
    · exact fun hi => ⟨_, ⟨⟨i, rfl⟩, i, hi, rfl⟩, t, rfl⟩
  have hf : (unnumbered (Published3.FramedLink.reorient L ε)).framing = (unnumbered L).framing := by
    ext v
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, _, rfl⟩
    · rintro ⟨i, t, rfl⟩
      refine ⟨i, Knot.Link.flip (ε i) t, ?_⟩
      show _ = (⟨L.toFun i (Knot.Link.flip (ε i) (Knot.Link.flip (ε i) t)),
        L.framing i (Knot.Link.flip (ε i) (Knot.Link.flip (ε i) t))⟩ : TangentBundle 𝓘(ℝ, F) F)
      rw [Knot.Link.flip_flip]
  -- every vector of the framing field is attached at a point of a component
  have hpt : ∀ {x ν : F}, (⟨x, ν⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ (unnumbered L).framing →
      ∃ i, x ∈ range (L.toFun i) := by
    rintro x ν ⟨i, t, hi⟩
    exact ⟨i, t, (congrArg Bundle.TotalSpace.proj hi).symm⟩
  refine ⟨h.1, Set.ext fun z => ?_⟩
  show z ∈ _ '' T.strands ↔ _
  rw [h.2]
  constructor
  · rintro ⟨⟨x, τ, w, X⟩, ⟨h1, ⟨ν, hν, b, hb, a, h2⟩, h3⟩, rfl⟩
    obtain ⟨i, hi⟩ := hpt hν
    have h4 := fun τ => mem_tangents_reorient_iff L ε i (τ := τ) hi
    rcases hε : ε i with _ | _ <;> rw [hε] at h4
    · exact mem_of_eq_of_mem (if_neg fun hx => Bool.false_ne_true (hε.symm.trans ((hmem hi).1 hx)))
        ⟨(h4 τ).2 h1, ⟨ν, hf ▸ hν, b, hb, a, h2⟩, h3⟩
    · refine mem_of_eq_of_mem (if_pos ((hmem hi).2 hε))
        ⟨(h4 (-τ)).2 ?_, ⟨ν, hf ▸ hν, b, hb, -a, h2.trans ?_⟩, h3⟩
      · exact (neg_neg τ).symm ▸ h1
      · exact congrArg (b • ν + ·) (neg_smul_neg a τ).symm
  · obtain ⟨x, τ, w, X⟩ := z
    rintro ⟨h1, ⟨ν, hν, b, hb, a, h2⟩, h3⟩
    rw [hf] at hν
    obtain ⟨i, hi⟩ := hpt hν
    have h4 := (mem_tangents_reorient_iff L ε i (τ := τ) hi).1 h1
    rcases hε : ε i with _ | _ <;> rw [hε] at h4
    · exact ⟨_, ⟨h4, ⟨ν, hν, b, hb, a, h2⟩, h3⟩,
        if_neg fun hx => Bool.false_ne_true (hε.symm.trans ((hmem hi).1 hx))⟩
    · refine ⟨⟨x, -τ, w, X⟩, ⟨h4, ⟨ν, hν, b, hb, -a, h2.trans ?_⟩, h3⟩,
        (if_pos ((hmem hi).2 hε)).trans ?_⟩
      · exact congrArg (b • ν + ·) (neg_smul_neg a τ).symm
      · exact sigma_tangent_ext rfl (Prod.ext (neg_neg τ) rfl)

/-- **The first component is reversed**: for a ribbon graph that is the framed link `L` with the
colours `c`, the reversal of the annulus along the first component gives the framed link `L` with
its first component reversed, with the same colours. -/
theorem isFramedLink_reverseAnnuli_first {L : Knot.FramedLink F (n + 1)}
    (h : Published3.RibbonGraph.IsFramedLink T (unnumbered L) c) :
    Published3.RibbonGraph.IsFramedLink (reverseAnnuli {range (L.toFun 0)} T)
      (unnumbered (Published3.FramedLink.reorient L fun i => i == 0)) c := by
  have h1 : {K | ∃ i : Fin (n + 1), (i == 0) = true ∧ range (L.toFun i) = K} =
      {range (L.toFun 0)} := by
    ext K
    exact ⟨fun ⟨i, hi, hK⟩ => (beq_iff_eq.1 hi ▸ hK).symm,
      fun hK => ⟨0, beq_self_eq_true _, hK.symm⟩⟩
  exact h1 ▸ isFramedLink_reverseAnnuli h fun i => i == 0

end FramedLink

end Published2.RibbonGraph
