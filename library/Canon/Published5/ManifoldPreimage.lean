import Canon.Lemmas.Published5.EmbeddingFamily

/-!
# Preimages of structured manifolds

The preimage `f⁻¹(M)` of a closed manifold `M` of `V` under an open embedding `f` of `V` in itself
is again one, and a structure of `M` is pulled back to it. It depends continuously on `M` and, in a
smooth family, on `f`.

## Main definitions

* `Published5.submanifoldPreimage`: the preimage of a closed submanifold.
* `Published5.ManifoldSpace.preimage`: the preimage of a manifold with a structure.

## Main results

* `Published5.ManifoldSpace.continuous_preimage`: preimages in families.
-/

open Bundle Filter HigherBord Set Function Topology
open scoped ContDiff

noncomputable section

namespace Published5

section Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

omit [FiniteDimensional ℝ V] in
/-- A local equation of a set becomes a local equation of its preimage. -/
theorem isLocalEquation_preimage {f : V → V} (hf : ContDiff ℝ ∞ f) {x : V}
    (hx : Surjective (fderiv ℝ f x)) {M : Set V} {c : ℕ} {F : V → Fin c → ℝ}
    (hF : IsLocalEquation M (f x) F) : IsLocalEquation (f ⁻¹' M) x (F ∘ f) :=
  hF.comp_contDiff hf fun y => by
    obtain ⟨w, rfl⟩ := hF.2.1 y
    obtain ⟨v, rfl⟩ := hx w
    exact ⟨v, rfl⟩

/-- The preimage of a closed submanifold under a smooth map with surjective derivatives. -/
def submanifoldPreimage {f : V → V} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, Surjective (fderiv ℝ f x))
    (M : ClosedSubmanifold (univ : Set V) d) : ClosedSubmanifold (univ : Set V) d :=
  ⟨f ⁻¹' M.1, subset_univ _, by
    rw [inter_univ]
    have hM : IsClosed M.1 := closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)
    exact (hM.preimage hf.continuous).closure_subset,
    fun x hx => by
      obtain ⟨c, F, hc, hF⟩ := M.2.2.2 _ hx
      exact ⟨c, _, hc, isLocalEquation_preimage hf (hf' x) hF⟩⟩

/-- The tangent vectors of a preimage are those that the derivative sends to tangent vectors. -/
theorem tangentSpace_preimage {f : V → V} (hf : ContDiff ℝ ∞ f) {M : Set V}
    (hM : IsSubmanifold d M) {x : V} (hx : f x ∈ M) (hf' : Surjective (fderiv ℝ f x)) :
    tangentSpace (f ⁻¹' M) x = (tangentSpace M (f x)).comap (fderiv ℝ f x : V →ₗ[ℝ] V) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF⟩ := hM _ hx
  exact tangentSpace_preimage_of_transverse hf hx hF
    (by rw [LinearMap.range_eq_top.2 hf', top_sup_eq])

/-- The preimages of a submanifold under a smooth family of embeddings depend continuously on the
parameter and the submanifold. -/
theorem IsEmbeddingFamily.continuous_preimage {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {U : Set B} {e : B × V → V} (h : IsEmbeddingFamily U e) :
    Continuous (Y := SubmanifoldSpace (univ : Set V) d)
      fun p : U × SubmanifoldSpace (univ : Set V) d => submanifoldPreimage (h.contDiff p.1.2)
        (fun v => (h.bijective_fderiv p.1 p.1.2 v).2) p.2 := by
  have : ProperSpace B := FiniteDimensional.proper ℝ B
  have : LocallyCompactSpace U := h.isOpen.locallyCompactSpace
  refine continuous_of_forall_basicNhd fun b M s hs hM => ?_
  obtain ⟨K, k, ε, hK, -, hεc, hε, hsub⟩ := hs _ hM
  obtain ⟨K', δ, hK', hδ, hev⟩ := h.exists_preimage_mem_basicNhd b.2 M rfl hK k hεc hε
  exact ⟨K', k + 1, fun _ => δ, hK', subset_univ _, continuous_const, fun _ => hδ,
    (continuous_subtype_val.continuousAt.eventually hev).mono fun b hb N hN =>
      hsub (hb N hN _ rfl)⟩

end Submanifold

namespace ManifoldSpace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The **preimage** `f⁻¹(M)` of a structured manifold under a smooth map with bijective
derivatives. The structure is pulled back along the derivative of `f`. -/
def preimage {f : V → V} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, Bijective (fderiv ℝ f x))
    (M : ManifoldSpace F E d V) : ManifoldSpace F E d V where
  manifold := submanifoldPreimage hf (fun x => (hf' x).2) M.manifold
  toFun q := M.toFun ⟨(f q.1.1, fderiv ℝ f q.1.1 q.1.2), q.2.1,
    (tangentSpace_preimage hf M.manifold.2.2.2 q.2.1 (hf' _).2).le q.2.2⟩
  continuous_toFun := M.continuous_toFun.comp <| Continuous.subtype_mk
    ((hf.continuous.comp continuous_subtype_val.fst).prodMk
      ((hf.continuous_fderiv_apply (by simp)).comp continuous_subtype_val)) _
  exists_linearEquiv x := by
    obtain ⟨b, L, hL⟩ := M.exists_linearEquiv ⟨f x, x.2⟩
    let A : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective (fderiv ℝ f x : V →ₗ[ℝ] V) (hf' x)
    have hA : (tangentSpace (f ⁻¹' M.manifold.1) (x : V)).map (A : V →ₗ[ℝ] V) =
        tangentSpace M.manifold.1 (f x) := by
      rw [tangentSpace_preimage hf M.manifold.2.2.2 x.2 (hf' _).2]
      exact Submodule.map_comap_eq_of_surjective (hf' x).2 _
    exact ⟨b, (A.ofSubmodules _ _ hA).trans L, fun v => hL (A.ofSubmodules _ _ hA v)⟩

/-- The value of the structure of a preimage. -/
theorem exists_toFun_eq_of_preimage {f : V → V} {hf : ContDiff ℝ ∞ f}
    {hf' : ∀ x, Bijective (fderiv ℝ f x)} {M N : ManifoldSpace F E d V} (h : N = M.preimage hf hf')
    {q : V × V} (hq : q ∈ tangentVectors N.manifold.1) :
    ∃ hq' : (f q.1, fderiv ℝ f q.1 q.2) ∈ tangentVectors M.manifold.1,
      N.toFun ⟨q, hq⟩ = M.toFun ⟨_, hq'⟩ := by
  subst h
  exact ⟨_, rfl⟩

/-- **Preimages in families.** The preimages of a continuous family of structured manifolds under
maps of a smooth family of embeddings form a continuous family. It may be continued by the empty
manifold to parameters near which the preimages leave each compact set. -/
theorem continuous_preimage {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] {U : Set B} {e : B × V → V} (h : IsEmbeddingFamily U e) {P : Type*}
    [TopologicalSpace P] {b : P → B} {m f : P → ManifoldSpace F E d V} (hb : Continuous b)
    (hm : Continuous m) (hf : ∀ p, b p ∈ U → ∃ (h : ContDiff ℝ ∞ fun v => e (b p, v))
      (h' : ∀ v, Bijective (fderiv ℝ (fun v => e (b p, v)) v)), f p = (m p).preimage h h')
    (hf₀ : ∀ p, b p ∉ U → (f p).manifold.1 = ∅ ∧
      ∀ K : Set V, IsCompact K → ∀ᶠ q in 𝓝 p, Disjoint (f q).manifold.1 K) : Continuous f := by
  obtain ⟨hm1, hm2⟩ := continuous_iff.1 hm
  have hbU : ∀ q : {q : P × (V × V) // q.2 ∈ tangentVectors (f q.1).manifold.1}, b q.1.1 ∈ U :=
    fun q => by_contra fun hq => (hf₀ _ hq).1.le q.2.1
  refine continuous_iff.2 ⟨continuous_iff_continuousAt.2 fun p => ?_, ?_⟩
  · by_cases hp : b p ∈ U
    · have ho : IsOpen (b ⁻¹' U) := h.isOpen.preimage hb
      refine (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hp⟩)).1 ?_
      have hbU : Continuous fun q : b ⁻¹' U => (⟨b q, q.2⟩ : U) :=
        (hb.comp continuous_subtype_val).subtype_mk _
      have hc := (h.continuous_preimage (d := d)).comp
        (hbU.prodMk (hm1.comp continuous_subtype_val))
      refine hc.continuousAt.congr (.of_forall fun q => ?_)
      obtain ⟨h1, h2, h3⟩ := hf q q.2
      exact (congrArg forget h3).symm
    · exact tendsto_of_forall_disjoint (hf₀ p hp).1 (hf₀ p hp).2
  · have hq : ∀ q : {q : P × (V × V) // q.2 ∈ tangentVectors (f q.1).manifold.1},
        ∃ hq : (e (b q.1.1, q.1.2.1), fderiv ℝ (fun v => e (b q.1.1, v)) q.1.2.1 q.1.2.2) ∈
          tangentVectors (m q.1.1).manifold.1, (f q.1.1).toFun ⟨q.1.2, q.2⟩ =
            (m q.1.1).toFun ⟨_, hq⟩ := fun q => by
      obtain ⟨h1, h2, h3⟩ := hf q.1.1 (hbU q)
      exact exists_toFun_eq_of_preimage h3 q.2
    have hφ : Continuous fun q : {q : P × (V × V) // q.2 ∈ tangentVectors (f q.1).manifold.1} =>
        (⟨(q.1.1, (e (b q.1.1, q.1.2.1), fderiv ℝ (fun v => e (b q.1.1, v)) q.1.2.1 q.1.2.2)),
          (hq q).choose⟩ : {q : P × (V × V) // q.2 ∈ tangentVectors (m q.1).manifold.1}) := by
      refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q => ?_) _
      have h1 : ContinuousAt (fun q : {q : P × (V × V) // q.2 ∈ tangentVectors
          (f q.1).manifold.1} => (b q.1.1, q.1.2.1)) q := by fun_prop
      have h2 : ContinuousAt (fun q : {q : P × (V × V) // q.2 ∈ tangentVectors
          (f q.1).manifold.1} => (b q.1.1, q.1.2.1, q.1.2.2)) q := by fun_prop
      exact continuousAt_subtype_val.fst.prodMk ((ContinuousAt.comp (x := q)
        (h.contDiffAt (hbU q) _).continuousAt h1).prodMk (ContinuousAt.comp (x := q)
          (g := fun p : B × V × V => fderiv ℝ (fun v => e (p.1, v)) p.2.1 p.2.2)
            (h.continuousAt_fderiv_apply (hbU q)) h2))
    exact (hm2.comp hφ).congr fun q => (hq q).choose_spec.symm

end ManifoldSpace

end Published5
