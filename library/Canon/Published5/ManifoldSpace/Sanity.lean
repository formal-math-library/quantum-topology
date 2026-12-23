import Canon.Bordism.Higher.SubmanifoldSpace.Sanity
import Canon.Lemmas.CobordismProgram.StrictLifts.Contractible
import Canon.Lemmas.Published5.ManifoldLifts
import Canon.Published5.FlatManifold
import Canon.Published5.ManifoldContinuity
import Canon.Published5.ManifoldFamily
import Canon.Published5.SubmanifoldTranslation
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for the space of closed manifolds with a tangential structure

* A non-empty manifold of dimension `d` needs fibres of dimension `d`, and a structure in a fibre
  bundle lies over a continuous map to the base.
* Two different structured manifolds are separated by an open set, also when only their structures
  differ.
* Manifolds of dimension `0` with one point: they form a copy of `V × X` for labels in `X`, and the
  points that go to infinity tend to the empty manifold, whatever their labels are.
* The frames of `ℝ^n` that are multiples of the standard one by a function form a copy of the space
  of these functions, with the compact-open topology.
* The lifts of the Gauss map of a closed submanifold of `ℝ^n` are its structures that send each
  tangent vector to itself. Their space is homotopy equivalent to that of all structures.
* Each closed submanifold of `ℝ^n` has its Gauss map as structure, for the identity of `BO(d)`, and
  with these structures they form a copy of the space of closed submanifolds.
-/

namespace Published5.ManifoldSpaceSanity

open Bundle CobordismProgram Filter HigherBord Set Topology
open scoped ContinuousMap unitInterval

section General

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A family of structured manifolds tends to the empty one exactly when it leaves each compact
set. -/
theorem tendsto_empty_iff {P : Type*} {l : Filter P} {f : P → ManifoldSpace F E d V} :
    Tendsto f l (𝓝 .empty) ↔ ∀ K, IsCompact K → ∀ᶠ p in l, (f p).manifold.1 ∩ K = ∅ := by
  constructor
  · intro h K hK
    exact h.eventually (((SubmanifoldSpaceSanity.isOpen_setOf_misses hK (subset_univ K)).preimage
      ManifoldSpace.continuous_forget).mem_nhds (empty_inter K))
  · intro h
    have h0 := nhds_inf (a := (.empty : ManifoldSpace F E d V))
      (t₁ := .induced ManifoldSpace.forget inferInstance)
      (t₂ := .generateFrom {s | ∃ C O, IsCompact C ∧ IsOpen O ∧ s = ManifoldSpace.valuesIn C O})
    refine Tendsto.mono_right ?_ h0.ge
    rw [tendsto_inf, nhds_induced, tendsto_comap_iff,
      TopologicalSpace.tendsto_nhds_generateFrom_iff]
    refine ⟨tendsto_of_forall_disjoint rfl fun K hK => (h K hK).mono fun p hp =>
      disjoint_iff_inter_eq_empty.2 hp, ?_⟩
    rintro _ ⟨C, O, hC, -, rfl⟩ -
    filter_upwards [h _ (hC.image continuous_fst)] with p hp q hq
    exact (hp.le ⟨q.2.1, q.1, hq, rfl⟩).elim

/-- A structure in a fibre bundle lies over a continuous map from the manifold to the base. -/
theorem exists_continuous_base [TopologicalSpace X] [TopologicalSpace F]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] (M : ManifoldSpace F E d V) :
    ∃ f : C(M.manifold.1, X), ∀ q, (M.toFun q).1 = f ⟨q.1.1, q.2.1⟩ := by
  refine ⟨⟨fun x => (M.toFun ⟨(x, 0), x.2, zero_mem _⟩).1, (FiberBundle.continuous_proj F E).comp
    (M.continuous_toFun.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))⟩,
    fun q => ?_⟩
  obtain ⟨b, L, hL⟩ := M.exists_linearEquiv ⟨q.1.1, q.2.1⟩
  exact (congrArg TotalSpace.proj (hL ⟨q.1.2, q.2.2⟩)).trans (congrArg TotalSpace.proj (hL 0)).symm

/-- On a connected manifold with a structure in the trivial bundle over a discrete set of labels,
all tangent vectors have the same label. -/
theorem label_eq {X F : Type} [TopologicalSpace X] [DiscreteTopology X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (M : ManifoldSpace F (Trivial X F) d V) (hM : IsPreconnected M.manifold.1)
    (q q' : tangentVectors M.manifold.1) : (M.toFun q).1 = (M.toFun q').1 := by
  obtain ⟨f, hf⟩ := exists_continuous_base M
  rw [hf, hf]
  exact PreconnectedSpace.constant (isPreconnected_iff_preconnectedSpace.1 hM) f.continuous

variable [FiniteDimensional ℝ V]

/-- If no fibre of `E` has dimension `d`, the only `d`-manifold with an `E`-structure is empty. -/
theorem eq_empty_of_finrank_ne (h : ∀ x, Module.finrank ℝ (E x) ≠ d)
    (M : ManifoldSpace F E d V) : M = .empty := by
  have hM : M.manifold.1 = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨b, L, -⟩ := M.exists_linearEquiv ⟨x, hx⟩
    exact h b (L.finrank_eq.symm.trans (finrank_tangentSpace M.manifold.2.2.2 hx))
  exact ManifoldSpace.ext hM fun _ _ h' => h'.1.elim

/-- Two different structured manifolds are separated by an open set. -/
theorem t1Space [T1Space (TotalSpace F E)] : T1Space (ManifoldSpace F E d V) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine t1Space_iff_exists_open.2 fun M N hne => ?_
  by_cases h : M.forget = N.forget
  · obtain ⟨q, hM, hN, hq⟩ : ∃ q hM hN, M.toFun ⟨q, hM⟩ ≠ N.toFun ⟨q, hN⟩ := by
      by_contra! h'
      exact hne (ManifoldSpace.ext (congrArg Subtype.val h) h')
    refine ⟨ManifoldSpace.valuesIn {q} {N.toFun ⟨q, hN⟩}ᶜ,
      ManifoldSpace.isOpen_valuesIn isCompact_singleton isOpen_compl_singleton, ?_,
      fun hN' => hN' ⟨q, hN⟩ rfl rfl⟩
    rintro ⟨_, _⟩ rfl
    exact hq
  · have := SubmanifoldSpaceSanity.t1Space (d := d) (isOpen_univ (X := V))
    obtain ⟨U, hU, hMU, hNU⟩ := t1Space_iff_exists_open.1 this h
    exact ⟨_, hU.preimage ManifoldSpace.continuous_forget, hMU, hNU⟩

end General

/-! ### Labelled points -/

section Point

variable {X : Type} [TopologicalSpace X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The point `v` of a vector space with the label `b`, as a structured manifold of dimension
`0`. -/
noncomputable def labelledPoint (p : V × X) : ManifoldSpace Unit (Trivial X Unit) 0 V where
  manifold := ⟨{p.1}, subset_univ _, by simp, ManifoldSpace.isSubmanifold_singleton p.1⟩
  toFun _ := ⟨p.2, ()⟩
  continuous_toFun := continuous_const
  exists_linearEquiv x :=
    have : Subsingleton (tangentSpace ({p.1} : Set V) (x : V)) :=
      Module.finrank_zero_iff.1
        (finrank_tangentSpace (ManifoldSpace.isSubmanifold_singleton p.1) x.2)
    ⟨p.2, .ofSubsingleton _ _, fun _ => rfl⟩

/-- The labelled points depend continuously on the point and on the label. -/
theorem continuous_labelledPoint : Continuous (labelledPoint : V × X → _) := by
  refine ManifoldSpace.continuous_iff.2 ⟨continuous_of_isGraphFamilyAt (fun p x _ =>
    ⟨0, fun q _ => q.1, by simp, by simp, .of_continuousAt continuousAt_fst,
      Eventually.of_forall fun q => ?_⟩) fun p x hx => ?_, ?_⟩
  · change q.2 = q.1.1 ↔ _
    simp [eq_comm]
  · have hc : Continuous fun q : (V × X) × V => q.2 - q.1.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 hx)] with q hq hq'
    exact hq (sub_eq_zero.2 hq')
  · exact (Trivial.isInducing_toProd X _).continuous_iff.2
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)

/-- A labelled point lies in an open set when its manifold meets it. -/
theorem labelledPoint_meets_iff {U : Set V} {p : V × X} :
    ((labelledPoint p).manifold.1 ∩ U).Nonempty ↔ p.1 ∈ U := by
  change ({p.1} ∩ U).Nonempty ↔ _
  simp

/-- The labelled points form a copy of `V × X` in the space of structured manifolds. -/
theorem isEmbedding_labelledPoint : IsEmbedding (labelledPoint : V × X → _) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hproj : Continuous fun e : TotalSpace Unit (Trivial X Unit) => e.1 :=
    (Trivial.isInducing_toProd X Unit).continuous.fst
  refine ⟨isInducing_iff_nhds.2 fun p =>
    le_antisymm (continuous_labelledPoint.tendsto p).le_comap fun s hs => ?_, fun p q h => ?_⟩
  · obtain ⟨U, O, hU, hpU, hO, hpO, hUO⟩ := mem_nhds_prod_iff'.1 hs
    have h1 := (SubmanifoldSpaceSanity.isOpen_setOf_meets (d := 0) isOpen_univ
      (hU.inter (Metric.isOpen_ball (x := p.1) (ε := 1)))).preimage
        (ManifoldSpace.continuous_forget (F := Unit) (E := Trivial X Unit))
    have h2 := ManifoldSpace.isOpen_valuesIn (d := 0)
      ((isCompact_closedBall p.1 1).prod (isCompact_singleton (x := (0 : V)))) (hO.preimage hproj)
    refine ⟨_, (h1.inter h2).mem_nhds
      ⟨labelledPoint_meets_iff.2 ⟨hpU, Metric.mem_ball_self one_pos⟩, fun _ _ => hpO⟩,
      fun q hq => hUO ?_⟩
    have h3 := labelledPoint_meets_iff.1 hq.1
    exact ⟨h3.1, hq.2 ⟨(q.1, 0), rfl, zero_mem _⟩ ⟨Metric.ball_subset_closedBall h3.2, rfl⟩⟩
  · have key : ∀ M, M = labelledPoint q → ∀ z : tangentVectors M.manifold.1,
        z.1.1 = q.1 ∧ (M.toFun z).1 = q.2 := by
      rintro _ rfl z
      exact ⟨z.2.1, rfl⟩
    obtain ⟨h1, h2⟩ := key _ h ⟨(p.1, 0), rfl, zero_mem _⟩
    exact Prod.ext h1 h2

/-- The labelled points that go to infinity tend to the empty manifold, whatever their labels
are. -/
theorem tendsto_labelledPoint :
    Tendsto (labelledPoint : V × X → _) (comap Prod.fst (cocompact V)) (𝓝 .empty) :=
  tendsto_empty_iff.2 fun K hK => by
    filter_upwards [preimage_mem_comap hK.compl_mem_cocompact] with p hp
    exact not_nonempty_iff_eq_empty.1 (labelledPoint_meets_iff.not.2 hp)

end Point

/-! ### Frames of euclidean space -/

section Frame

variable {n : ℕ}

/-- The space `ℝ^n` with the standard frame multiplied by a function without zeros. -/
noncomputable def scaledFrame (u : C(EuclideanSpace ℝ (Fin n), {c : ℝ // c ≠ 0})) :
    ManifoldSpace (EuclideanSpace ℝ (Fin n)) (Trivial Unit (EuclideanSpace ℝ (Fin n))) n
      (EuclideanSpace ℝ (Fin n)) where
  manifold := (ManifoldSpace.flat n).manifold
  toFun q := ⟨(), (u q.1.1 : ℝ) • q.1.2⟩
  continuous_toFun := (Trivial.isInducing_toProd Unit _).continuous_iff.2 (continuous_const.prodMk
    ((continuous_subtype_val.comp (u.continuous.comp (continuous_fst.comp
      continuous_subtype_val))).smul (continuous_snd.comp continuous_subtype_val)))
  exists_linearEquiv x := ⟨(), (LinearEquiv.ofTop _ (tangentSpace_eq_top_of_mem_nhds
    univ_mem)).trans (LinearEquiv.smulOfNeZero ℝ _ _ (u x).2), fun _ => rfl⟩

/-- The scaled frames depend continuously on the function, for the compact-open topology. -/
theorem continuous_scaledFrame :
    Continuous (scaledFrame : C(EuclideanSpace ℝ (Fin n), {c : ℝ // c ≠ 0}) → _) := by
  have h : Continuous fun z : C(EuclideanSpace ℝ (Fin n), {c : ℝ // c ≠ 0}) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => (z.1 z.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
  rw [ManifoldSpace.continuous_iff]
  exact ⟨continuous_const, (Trivial.isInducing_toProd Unit _).continuous_iff.2
    (continuous_const.prodMk ((h.smul continuous_snd.snd).comp continuous_subtype_val))⟩

/-- The scaled frames of `ℝ^(n+1)` form a copy of the space of functions without zeros, with the
compact-open topology. -/
theorem isEmbedding_scaledFrame :
    IsEmbedding (scaledFrame : C(EuclideanSpace ℝ (Fin (n + 1)), {c : ℝ // c ≠ 0}) → _) := by
  have hmem (u : C(EuclideanSpace ℝ (Fin (n + 1)), {c : ℝ // c ≠ 0})) (x e) :
      (x, e) ∈ tangentVectors (scaledFrame u).manifold.1 :=
    ⟨trivial, (tangentSpace_eq_top_of_mem_nhds univ_mem).ge trivial⟩
  let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he (c : ℝ) : (c • e) 0 = c := by simp [e]
  refine ⟨⟨le_antisymm continuous_scaledFrame.le_induced (continuous_id_iff_le.1 ?_)⟩,
    fun u v h => ?_⟩
  · let _ : TopologicalSpace C(EuclideanSpace ℝ (Fin (n + 1)), {c : ℝ // c ≠ 0}) :=
      .induced scaledFrame inferInstance
    have h := (ManifoldSpace.continuous_iff.1
      (continuous_induced_dom (f := scaledFrame (n := n + 1)))).2
    have h1 := h.comp ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).subtype_mk
      fun q => hmem q.1 q.2 e)
    have h2 := (continuous_apply (0 : Fin (n + 1))).comp ((PiLp.continuous_ofLp 2 _).comp
      ((Trivial.isInducing_toProd Unit _).continuous.comp h1).snd)
    exact ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_induced_rng.2 (h2.congr fun q => he _))
  · have key : ∀ M, M = scaledFrame v → ∀ x (hx : (x, e) ∈ tangentVectors M.manifold.1),
        (M.toFun ⟨(x, e), hx⟩).2 0 = v x := by
      rintro _ rfl x hx
      exact he _
    exact ContinuousMap.ext fun x => Subtype.ext ((he _).symm.trans (key _ h x (hmem u x e)))

end Frame

/-! ### Lifts of the Gauss map -/

section Lift

variable {n d : ℕ} {Y : Type} [TopologicalSpace Y]

/-- **Lifts of the Gauss map are structures that keep the tangent vectors.** Let `ρ` be a continuous
map from a space `Y` to the planes at the points of `ℝ^n`, and `M` a closed submanifold of `ℝ^n`. A
map `g` from `M` to `Y` is continuous and lifts the Gauss map of `M`, which sends `x` to the tangent
plane at `x`, exactly if it is under one structure of `M` in the pullback of the tautological bundle
that sends each tangent vector to itself at the same point, and then under only one. -/
theorem isLift_iff_existsUnique
    (ρ : C(Y, EuclideanSpace ℝ (Fin n) × TopCat.infiniteGrassmannian d))
    (M : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin n))) d) (g : M.1 → Y) :
    (Continuous g ∧ ∀ x, ρ (g x) = (↑x, tangentPlane M x)) ↔
      ∃! N : ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (.comp .snd ρ)) d
        (EuclideanSpace ℝ (Fin n)), N.manifold = M ∧
          ∀ q (hM : q ∈ tangentVectors M.1) (hN : q ∈ tangentVectors N.manifold.1),
            (N.toFun ⟨q, hN⟩).1 = g ⟨q.1, hM.1⟩ ∧ (ρ (N.toFun ⟨q, hN⟩).1).1 = q.1 ∧
              (N.toFun ⟨q, hN⟩).2.vec = TopCat.finiteCoordinates n q.2 := by
  constructor
  · rintro ⟨hg, h⟩
    have hplane (x : M.1) : (ρ (g x)).2.1 = (tangentPlane M x).1 := by rw [h]
    refine ⟨⟨M, fun q => ⟨g ⟨q.1.1, q.2.1⟩, ⟨TopCat.finiteCoordinates n q.1.2,
      (hplane _).ge ⟨_, q.2.2, rfl⟩⟩⟩, continuous_induced_rng.2 (Continuous.prodMk ?_ ?_),
      fun x => ⟨g x, (Submodule.equivMapOfInjective _ (TopCat.finiteCoordinates_injective n)
        _).trans (LinearEquiv.ofEq _ _ (hplane x).symm), fun _ => rfl⟩⟩,
      ⟨rfl, fun q _ _ => ⟨rfl, congrArg Prod.fst (h _), rfl⟩⟩, ?_⟩
    · exact hg.comp (continuous_fst.comp continuous_subtype_val |>.subtype_mk _)
    · exact continuous_pi fun i => by
        simp only [TangentialFibre.vec, TopCat.finiteCoordinates_apply]
        split_ifs <;> fun_prop
    · rintro N ⟨rfl, hN⟩
      refine ManifoldSpace.ext rfl fun q hq _ => ?_
      obtain ⟨h1, -, h2⟩ := hN q hq hq
      generalize N.toFun ⟨q, hq⟩ = p at h1 h2
      obtain ⟨y, v⟩ := p
      obtain rfl : y = _ := h1
      exact congrArg (TotalSpace.mk _) (TangentialFibre.vec_injective h2)
  · rintro ⟨N, ⟨rfl, h⟩, -⟩
    have h0 (x : N.manifold.1) := h (x, 0) ⟨x.2, zero_mem _⟩ ⟨x.2, zero_mem _⟩
    refine ⟨(((continuous_fst.comp continuous_induced_dom).comp N.continuous_toFun).comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)).congr fun x => (h0 x).1,
      fun x => ?_⟩
    rw [← (h0 x).1]
    exact Prod.ext (h0 x).2.1 (apply_proj_eq_tangentPlane (fun q => (h q.1 q.2 q.2).2.2)
      ⟨(x, 0), x.2, zero_mem _⟩)

/-- **Structures and lifts of the Gauss map form homotopy equivalent spaces.** Let `θ : Y → BO(d)`
have the homotopy lifting property. The structured manifolds whose structure sends each tangent
vector to itself are those with a lift of their Gauss map through `θ`. Their inclusion into all
manifolds with a structure in `θ^*γ_d` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_lifts {θ : C(Y, TopCat.infiniteGrassmannian d)}
    (hθ : ∀ (Z : Type) [TopologicalSpace Z] (f : C(Z, Y))
      (H : C(Z × I, TopCat.infiniteGrassmannian d)), (∀ z, H (z, 0) = θ (f z)) →
        ∃ K : C(Z × I, Y), (∀ z, K (z, 0) = f z) ∧ ∀ p, θ (K p) = H p) :
    ∃ e : {N : ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
        (EuclideanSpace ℝ (Fin n)) // ∀ q, (N.toFun q).2.vec = TopCat.finiteCoordinates n q.1.2} ≃ₕ
      ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n)),
      ∀ N, e.toFun N = N.1 := by
  obtain ⟨Λ⟩ := StrictLifts.nonempty_pathLifting hθ
  obtain ⟨g, -, h0, h1, h2⟩ := exists_deform Λ (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) fun p : {p : ManifoldSpace
      (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n)) × I //
        p.2 ≠ 0 ∨ p.1 ∈ gaussLifts θ n} => p.2
  exact exists_homotopyEquiv_of_deformation g h0 h1 h2

/-- **The structures in the tautological bundle form a contractible space**, for each closed
submanifold of `ℝ^n`. -/
theorem contractibleSpace_structures
    (M : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin n))) d) :
    ContractibleSpace {N : ManifoldSpace (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (TopCat.infiniteGrassmannian d))) d (EuclideanSpace ℝ (Fin n)) //
        N.manifold = M} := by
  obtain ⟨g, hM, h0, h1, -⟩ := exists_deform (StrictLifts.idLifting d) continuous_subtype_val
    (c := fun _ : {N : ManifoldSpace (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (TopCat.infiniteGrassmannian d))) d (EuclideanSpace ℝ (Fin n)) //
        N.manifold = M} => 1) continuous_const fun _ => .inl one_ne_zero
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨gaussManifold M, rfl⟩, ⟨⟨⟨fun q =>
    ⟨g (q.2, q.1), (hM _ _).trans q.2.2⟩, (g.continuous.comp continuous_swap).subtype_mk _⟩,
      fun N => Subtype.ext (h0 N), fun N => Subtype.ext ((eq_gaussManifold (h1 N)).trans
        (congrArg gaussManifold ((hM N 1).trans N.2)))⟩⟩⟩

end Lift

/-- The closed submanifolds of `ℝ^n` with their Gauss maps form a copy of the space of closed
submanifolds of `ℝ^n`. -/
theorem isEmbedding_gaussManifold {n d : ℕ} :
    IsEmbedding fun M : SubmanifoldSpace (univ : Set (EuclideanSpace ℝ (Fin n))) d =>
      gaussManifold M :=
  .of_comp continuous_gaussManifold ManifoldSpace.continuous_forget .id

end Published5.ManifoldSpaceSanity
