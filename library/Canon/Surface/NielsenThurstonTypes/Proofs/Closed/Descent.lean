/-
Descent: a class reducible off a finite invariant set is reducible or has a smaller such set.
-/
import Canon.Lemmas.Surface.LoopGrowthTransfer
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Puncture
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Closed

/-!
# Descent

Let `φ` be a homeomorphism of a closed surface of genus at least one which keeps a finite set `R`,
and suppose that its class off `R` is reducible.  Then `φ` is reducible, or a homeomorphism `ψ` of
the same class keeps a smaller nonempty set `R'` and the loops of the complement of `R'` grow no
faster under `ψ` than those of the complement of `R` under `φ`.  If `R` is not one orbit, one
orbit and `φ` will do.  If it is, `Surface.isReducibleClass_or_hasSmallerOrbit` gives an open
piece of the complement of `R` which is homotopy equivalent to the complement of `R'` and on which
`ψ` is, up to homotopy in the complement of `R`, the map `φ`.

## Main results

* `Surface.isReducibleClass_or_exists_fewer`: the descent.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold unitInterval

noncomputable section

namespace Surface

section Loops

open CategoryTheory

variable {X : Type*} [TopologicalSpace X]

private abbrev pt (x : X) : FundamentalGroupoid X := FundamentalGroupoid.mk x

/-- The class of a path. -/
private def cl {x y : X} (p : Path x y) : pt x ⟶ pt y :=
  (⟦p⟧ : Path.Homotopic.Quotient x y)

private theorem cl_eq {x y : X} {p q : Path x y} (h : p.Homotopic q) : cl p = cl q :=
  Quotient.sound h

private theorem cl_surj {x y : X} (α : pt x ⟶ pt y) : ∃ p : Path x y, cl p = α := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient x y from α)
  exact ⟨p, hp⟩

private theorem cl_refl (x : X) : cl (Path.refl x) = 𝟙 (pt x) := rfl

private theorem cl_trans {x y z : X} (p : Path x y) (q : Path y z) :
    cl (p.trans q) = cl p ≫ cl q := rfl

private theorem cl_symm {x y : X} (p : Path x y) : cl p.symm = inv (cl p) :=
  (IsIso.inv_eq_of_hom_inv_id (g := cl p.symm) (Groupoid.comp_inv (cl p))).symm

private theorem cl_map_trans {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f)
    {x y z : Y} (p : Path x y) (q : Path y z) :
    cl ((p.trans q).map hf) = cl (p.map hf) ≫ cl (q.map hf) := by
  rw [Path.map_trans]
  rfl

private theorem cl_map_symm {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f)
    {x y : Y} (p : Path x y) : cl (p.symm.map hf) = inv (cl (p.map hf)) :=
  cl_symm (p.map hf)

/-- The element of the fundamental group given by a class of loops. -/
private def gp {x : X} (α : pt x ⟶ pt x) : FundamentalGroup X x := FundamentalGroup.fromPath α

private theorem gp_surj {x : X} (g : FundamentalGroup X x) : ∃ α : pt x ⟶ pt x, gp α = g :=
  ⟨FundamentalGroup.toPath g, rfl⟩

private theorem gp_comp_mem {x : X} {H : Subgroup (FundamentalGroup X x)} {α β : pt x ⟶ pt x}
    (hα : gp α ∈ H) (hβ : gp β ∈ H) : gp (α ≫ β) ∈ H := by
  exact H.mul_mem hβ hα

private theorem mem_of_eq {x : X} {H : Subgroup (FundamentalGroup X x)} {α β : pt x ⟶ pt x}
    (e : α = β) (h : gp β ∈ H) : gp α ∈ H := by
  rw [e]
  exact h

private theorem trans_mem {A : Set X} {x y z : X} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A) : ∀ t, (p.trans q) t ∈ A := fun t => by
  have h : (p.trans q) t ∈ range (p.trans q) := ⟨t, rfl⟩
  rw [Path.trans_range] at h
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact hp s
  · rw [← hs]
    exact hq s

private theorem path_induction_aux {x : X} (Q : ∀ y : X, (pt x ⟶ pt y) → Prop)
    (h : ∀ y₀ : X, ∃ N : Set X, IsOpen N ∧ y₀ ∈ N ∧ ∀ (y z : X) (τ : Path y z),
      (∀ t, τ t ∈ N) → ∀ α, Q y α → Q z (α ≫ cl τ))
    (f : C(I, X)) (α : pt x ⟶ pt (f 0)) (hα : Q (f 0) α) (p : Path (0 : I) 1) :
    Q (f 1) (α ≫ cl (p.map f.continuous)) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  choose N hN hmem hQ using h
  obtain ⟨t, t0, tm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun y => f ⁻¹' N y) (fun y => (hN y).preimage f.continuous)
    (fun s _ => mem_iUnion.2 ⟨f s, hmem _⟩)
  have heq : ∀ {a b : I} (p q : Path a b),
      cl (p.map f.continuous) = cl (q.map f.continuous) := fun p q =>
    cl_eq ((SimplyConnectedSpace.paths_homotopic p q).map f)
  have key : ∀ m, ∀ p : Path (0 : I) (t m), Q (f (t m)) (α ≫ cl (p.map f.continuous)) := by
    intro m
    induction m with
    | zero =>
      rw [t0]
      intro p
      have e : cl (p.map f.continuous) = 𝟙 (pt (f 0)) := heq p (Path.refl 0)
      rw [e, Category.comp_id]
      exact hα
    | succ m ih =>
      intro p
      obtain ⟨i, hi⟩ := ht m
      have hle : t m ≤ t (m + 1) := tm (Nat.le_succ m)
      let l : Path (t m) (t (m + 1)) :=
        { toFun := fun u => max (t m) (min (t (m + 1)) u)
          continuous_toFun := continuous_const.max (continuous_const.min continuous_id)
          source' := by
            rw [min_eq_right (unitInterval.nonneg' (t := t (m + 1)))]
            exact max_eq_left unitInterval.nonneg'
          target' := by
            rw [min_eq_left (unitInterval.le_one' (t := t (m + 1)))]
            exact max_eq_right hle }
      have hl : ∀ u, (l.map f.continuous) u ∈ N i := fun u =>
        hi ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
      have q : Path (0 : I) (t m) := PathConnectedSpace.somePath _ _
      have h1 := hQ i _ _ (l.map f.continuous) hl _ (ih q)
      rw [Category.assoc, ← cl_map_trans, heq (q.trans l) p] at h1
      exact h1
  have h1 := key n
  rw [hn n le_rfl] at h1
  exact h1 p

/-- A property of classes of paths which short paths keep is kept by all paths. -/
private theorem path_induction {x : X} (Q : ∀ y : X, (pt x ⟶ pt y) → Prop)
    (h : ∀ y₀ : X, ∃ N : Set X, IsOpen N ∧ y₀ ∈ N ∧ ∀ (y z : X) (τ : Path y z),
      (∀ t, τ t ∈ N) → ∀ α, Q y α → Q z (α ≫ cl τ))
    {y z : X} (τ : Path y z) (α : pt x ⟶ pt y) (hα : Q y α) : Q z (α ≫ cl τ) := by
  obtain ⟨f, hs, ht⟩ := τ
  subst hs
  subst ht
  exact path_induction_aux Q h f α hα ⟨ContinuousMap.id I, rfl, rfl⟩

/-- A subgroup which contains the loops through two members of a cover is everything. -/
private theorem eq_top_of_cover {x : X} (H : Subgroup (FundamentalGroup X x)) {κ : Type*}
    (W A : κ → Set X) (hW : ∀ i, IsOpen (W i)) (hWA : ∀ i, W i ⊆ A i)
    (hc : ∀ y, ∃ i, y ∈ W i) (a : κ → X) (hA : ∀ i, ∀ y ∈ A i, JoinedIn (A i) y (a i))
    (q : ∀ i, pt (a i) ⟶ pt x)
    (hT : ∀ i j, ∀ z ∈ W i, z ∈ W j → ∀ (β : Path (a i) z) (β' : Path z (a j)),
      (∀ t, β t ∈ A i) → (∀ t, β' t ∈ A j) →
        gp (inv (q i) ≫ cl β ≫ cl β' ≫ q j) ∈ H) : H = ⊤ := by
  let Q : ∀ y : X, (pt x ⟶ pt y) → Prop := fun y α =>
    ∀ i, y ∈ W i → ∀ β : Path y (a i), (∀ t, β t ∈ A i) → gp (α ≫ cl β ≫ q i) ∈ H
  have hQ : ∀ {y z : X} (τ : Path y z) (α : pt x ⟶ pt y), Q y α → Q z (α ≫ cl τ) := by
    intro y z τ α
    refine path_induction Q (fun y₀ => ?_) τ α
    obtain ⟨j, hj⟩ := hc y₀
    refine ⟨W j, hW j, hj, fun y z τ hτ α hα i hz β hβ => ?_⟩
    have hzj : z ∈ W j := by simpa using hτ 1
    have hyj : y ∈ W j := by simpa using hτ 0
    obtain ⟨ε, hε⟩ := hA j z (hWA j hzj)
    have h1 := hα j hyj (τ.trans ε) (trans_mem (fun t => hWA j (hτ t)) hε)
    have h2 := hT j i z hzj hz ε.symm β (fun t => hε (unitInterval.symm t)) hβ
    refine mem_of_eq ?_ (gp_comp_mem h1 h2)
    simp [cl_trans, cl_symm]
  obtain ⟨i, hi⟩ := hc x
  obtain ⟨ε, hε⟩ := hA i x (hWA i hi)
  have h0 : Q x (inv (q i) ≫ cl ε.symm) := fun j hj β hβ => by
    refine mem_of_eq ?_ (hT i j x hi hj ε.symm β (fun t => hε (unitInterval.symm t)) hβ)
    simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨γ, rfl⟩ := gp_surj g
  obtain ⟨τ, hτ⟩ := cl_surj (cl ε ≫ q i ≫ γ ≫ inv (q i) ≫ inv (cl ε))
  refine mem_of_eq ?_ (hQ τ _ h0 i hi ε hε)
  simp [hτ, cl_symm]

private theorem exists_lift {Y : Type*} [TopologicalSpace Y] {k : C(Y, X)} (hk : IsEmbedding k)
    {u v : Y} (β : Path (k u) (k v)) (h : ∀ t, β t ∈ range k) :
    ∃ β' : Path u v, β'.map k.continuous = β := by
  choose f hf using h
  have hkf : ⇑k ∘ f = ⇑β := funext hf
  have hfc : Continuous f := hk.isInducing.continuous_iff.2 (by
    rw [hkf]
    exact β.continuous)
  exact ⟨⟨⟨f, hfc⟩, hk.injective ((hf 0).trans β.source),
    hk.injective ((hf 1).trans β.target)⟩, Path.ext (funext hf)⟩

private theorem joinedIn_sub {P : X → Prop} {N : Set X} (hN : ∀ x ∈ N, P x) {z p : Subtype P}
    (h : JoinedIn N z.1 p.1) : JoinedIn (Subtype.val ⁻¹' N) z p := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨⟨⟨fun t => ⟨γ t, hN _ (hγ t)⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
    Subtype.ext γ.target⟩, hγ⟩

/-- A space with a finite cover by pieces with finitely generated groups, which meet in finitely
many places, has a finitely generated group. -/
private theorem fg_of_cover [PathConnectedSpace X] {κ : Type*} [Finite κ] (Y : κ → Type*)
    [∀ i, TopologicalSpace (Y i)] [∀ i, PathConnectedSpace (Y i)] (k : ∀ i, C(Y i, X))
    (hk : ∀ i, IsEmbedding (k i)) (hfg : ∀ i (b : Y i), Group.FG (FundamentalGroup (Y i) b))
    (W : κ → Set X) (hW : ∀ i, IsOpen (W i)) (hWA : ∀ i, W i ⊆ range (k i))
    (hc : ∀ y, ∃ i, y ∈ W i)
    (hF : ∀ i j, ∃ F : Set X, F.Finite ∧ ∀ z ∈ W i, z ∈ W j →
      ∃ p ∈ F, JoinedIn (range (k i) ∩ range (k j)) z p) (x : X) :
    Group.FG (FundamentalGroup X x) := by
  have b : ∀ i, Y i := fun i => (PathConnectedSpace.nonempty (X := Y i)).some
  have r : ∀ i, Path (k i (b i)) x := fun i => PathConnectedSpace.somePath _ _
  have hL : ∀ i, ∃ T : Set (FundamentalGroup X x), T.Finite ∧
      ∀ l : Path (k i (b i)) (k i (b i)), (∀ t, l t ∈ range (k i)) →
        gp (inv (cl (r i)) ≫ cl l ≫ cl (r i)) ∈ Subgroup.closure T := by
    intro i
    obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 (hfg i (b i))
    let f : FundamentalGroup (Y i) (b i) →* FundamentalGroup X x :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (r i)).toMonoidHom.comp
        (FundamentalGroup.map (k i) (b i))
    refine ⟨f '' T, hTf.image f, fun l hl => ?_⟩
    obtain ⟨l', rfl⟩ := exists_lift (hk i) l hl
    have h1 : f (gp (cl l')) ∈ Subgroup.closure (f '' T) := by
      rw [← MonoidHom.map_closure, hT]
      exact Subgroup.mem_map_of_mem f (Subgroup.mem_top _)
    have h2 : gp (inv (cl (r i)) ≫ cl (l'.map (k i).continuous) ≫ cl (r i)) =
        f (gp (cl l')) := by
      rw [← cl_symm]
      rfl
    rw [h2]
    exact h1
  choose T hTf hT using hL
  choose F hFf hF using hF
  have hJ : ∀ i (p : X), ∃ γ : Path (k i (b i)) p,
      p ∈ range (k i) → ∀ t, γ t ∈ range (k i) := by
    intro i p
    by_cases hp : p ∈ range (k i)
    · obtain ⟨u, rfl⟩ := hp
      exact ⟨(PathConnectedSpace.somePath (b i) u).map (k i).continuous, fun _ t => ⟨_, rfl⟩⟩
    · exact ⟨PathConnectedSpace.somePath _ _, fun h => absurd h hp⟩
  choose c hcm using hJ
  let e : κ → κ → X → FundamentalGroup X x := fun i j p =>
    gp (inv (cl (r i)) ≫ cl (c i p) ≫ inv (cl (c j p)) ≫ cl (r j))
  let G : Set (FundamentalGroup X x) := (⋃ i, T i) ∪ ⋃ i, ⋃ j, e i j '' F i j
  have hG : G.Finite := (finite_iUnion hTf).union
    (finite_iUnion fun i => finite_iUnion fun j => (hFf i j).image _)
  have hTG : ∀ i, Subgroup.closure (T i) ≤ Subgroup.closure G := fun i =>
    Subgroup.closure_mono fun g hg => Or.inl (mem_iUnion.2 ⟨i, hg⟩)
  refine Group.fg_iff.2 ⟨G, eq_top_of_cover (Subgroup.closure G) W (fun i => range (k i)) hW hWA
    hc (fun i => k i (b i)) ?_ (fun i => cl (r i)) ?_, hG⟩
  · rintro i _ ⟨u, rfl⟩
    exact ⟨(PathConnectedSpace.somePath u (b i)).map (k i).continuous, fun t => ⟨_, rfl⟩⟩
  · intro i j z hzi hzj β β' hβ hβ'
    obtain ⟨p, hp, ε, hε⟩ := hF i j z hzi hzj
    have hp' : p ∈ range (k i) ∩ range (k j) := by
      have h := hε 1
      rwa [ε.target] at h
    have h1 := hTG i (hT i ((β.trans ε).trans (c i p).symm)
      (trans_mem (trans_mem hβ fun t => (hε t).1)
        fun t => hcm i p hp'.1 (unitInterval.symm t)))
    have h2 : gp (inv (cl (r i)) ≫ cl (c i p) ≫ inv (cl (c j p)) ≫ cl (r j)) ∈
        Subgroup.closure G := Subgroup.subset_closure
      (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, p, hp, rfl⟩⟩))
    have h3 := hTG j (hT j ((c j p).trans (ε.symm.trans β'))
      (trans_mem (hcm j p hp'.2) (trans_mem (fun t => (hε (unitInterval.symm t)).2) hβ')))
    refine mem_of_eq ?_ (gp_comp_mem h1 (gp_comp_mem h2 h3))
    simp [cl_trans, cl_symm]

private theorem fg_of_simplyConnected [SimplyConnectedSpace X] (x : X) :
    Group.FG (FundamentalGroup X x) := by
  refine Group.fg_iff.2 ⟨∅, eq_top_iff.2 fun g _ => ?_, finite_empty⟩
  obtain ⟨α, rfl⟩ := gp_surj g
  obtain ⟨p, rfl⟩ := cl_surj α
  have h : gp (cl p) = 1 :=
    congrArg gp (cl_eq (SimplyConnectedSpace.paths_homotopic p (Path.refl x)))
  rw [h]
  exact Subgroup.one_mem _

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem pathConnectedSpace_punctured : PathConnectedSpace ({0}ᶜ : Set Plane) := by
  refine isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank ?_ 0)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast Nat.one_lt_two

/-- The punctured plane is covered by four half planes. -/
private theorem fg_punctured (x : ({0}ᶜ : Set Plane)) :
    Group.FG (FundamentalGroup ({0}ᶜ : Set Plane) x) := by
  have := pathConnectedSpace_punctured
  let f : Fin 2 × Bool → (Plane →L[ℝ] ℝ) := fun s =>
    if s.2 then EuclideanSpace.proj s.1 else -EuclideanSpace.proj s.1
  let C : Fin 2 × Bool → Set Plane := fun s => {v | 0 < f s v}
  have hconv : ∀ s, Convex ℝ (C s) := fun s =>
    convex_halfSpace_gt (f s).toLinearMap.isLinear 0
  have hne : ∀ s, (C s).Nonempty := by
    rintro ⟨i, _ | _⟩
    · exact ⟨EuclideanSpace.single i (-1), by simp [C, f]⟩
    · exact ⟨EuclideanSpace.single i 1, by simp [C, f]⟩
  have hC : ∀ s, C s ⊆ ({0}ᶜ : Set Plane) := by
    intro s v hv h0
    have h0' : v = 0 := h0
    have hv' : 0 < f s v := hv
    rw [h0', map_zero] at hv'
    exact lt_irrefl _ hv'
  have : ∀ s, ContractibleSpace (C s) := fun s => (hconv s).contractibleSpace (hne s)
  have hWA : ∀ s, {u : ({0}ᶜ : Set Plane) | u.1 ∈ C s} ⊆
      range (ContinuousMap.inclusion (hC s)) := fun s u hu => ⟨⟨u.1, hu⟩, rfl⟩
  refine fg_of_cover (fun s => C s) (fun s => ContinuousMap.inclusion (hC s))
    (fun s => IsEmbedding.inclusion (hC s)) (fun s b => fg_of_simplyConnected b)
    (fun s => {u | u.1 ∈ C s})
    (fun s => isOpen_lt continuous_const ((f s).continuous.comp continuous_subtype_val))
    hWA ?_ ?_ x
  · rintro ⟨v, hv⟩
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (by
        show v = 0
        ext i
        simpa using h i)
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨(i, false), by simpa [C, f] using h⟩
    · exact ⟨(i, true), by simpa [C, f] using h⟩
  · intro s t
    by_cases h : (C s ∩ C t).Nonempty
    · obtain ⟨p, hp⟩ := h
      refine ⟨{⟨p, hC s hp.1⟩}, finite_singleton _, fun z hz hz' => ⟨_, rfl, ?_⟩⟩
      have hj : JoinedIn (C s ∩ C t) z.1 p :=
        (((hconv s).inter (hconv t)).isPathConnected ⟨p, hp⟩).joinedIn z.1 ⟨hz, hz'⟩ p hp
      exact (joinedIn_sub (fun v hv => hC s hv.1) (z := z) (p := ⟨p, hC s hp.1⟩) hj).mono
        fun u hu => ⟨hWA s hu.1, hWA t hu.2⟩
    · exact ⟨∅, finite_empty, fun z hz hz' => (h ⟨z.1, hz, hz'⟩).elim⟩

private theorem plane_sub (B : Set Plane) (hB : B = univ ∨ B = {0}ᶜ) :
    PathConnectedSpace B ∧ ∀ b : B, Group.FG (FundamentalGroup B b) := by
  rcases hB with rfl | rfl
  · have : ContractibleSpace (univ : Set Plane) := convex_univ.contractibleSpace univ_nonempty
    exact ⟨inferInstance, fun b => fg_of_simplyConnected b⟩
  · exact ⟨pathConnectedSpace_punctured, fg_punctured⟩

/-- Every point is the centre of a plane which has no other point of a given finite set. -/
private theorem exists_plane [T2Space X] [ChartedSpace Plane X] {R : Set X} (hR : R.Finite)
    (s : X) : ∃ j : C(Plane, X), IsOpenEmbedding j ∧ j 0 = s ∧ (∀ v, j v ∈ R → v = 0) ∧
      ({v | j v ∉ R} = univ ∨ {v | j v ∉ R} = {0}ᶜ) := by
  have hO : IsOpen (R \ {s})ᶜ := (hR.subset diff_subset).isClosed.isOpen_compl
  let c := chartAt Plane s
  have ho : IsOpen (c.target ∩ c.symm ⁻¹' (R \ {s})ᶜ) := c.symm.isOpen_inter_preimage hO
  have hcs : c.symm (c s) = s := c.left_inv (mem_chart_source Plane s)
  have hm : c s ∈ c.target ∩ c.symm ⁻¹' (R \ {s})ᶜ := by
    refine ⟨mem_chart_target Plane s, ?_⟩
    show c.symm (c s) ∈ (R \ {s})ᶜ
    rw [hcs]
    exact fun h => h.2 rfl
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho _ hm
  obtain ⟨u, us, ut, u0⟩ : ∃ u : OpenPartialHomeomorph Plane Plane,
      u.source = univ ∧ u.target = Metric.ball (c s) r ∧ u 0 = c s :=
    ⟨OpenPartialHomeomorph.univBall (c s) r, OpenPartialHomeomorph.univBall_source _ _,
      OpenPartialHomeomorph.univBall_target _ hr, OpenPartialHomeomorph.univBall_apply_zero _ _⟩
  have hu : ∀ v, u v ∈ Metric.ball (c s) r := fun v => by
    rw [← ut]
    exact u.map_source (by rw [us]; trivial)
  have hsrc : (u.trans c.symm).source = univ := eq_univ_of_forall fun v => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by rw [us]; trivial, (hb (hu v)).1⟩
  have hj : IsOpenEmbedding (u.trans c.symm) := by
    exact (u.trans c.symm).to_isOpenEmbedding hsrc
  have h0 : (u.trans c.symm) 0 = s := by
    show c.symm (u 0) = s
    rw [u0, hcs]
  have hz : ∀ v, (u.trans c.symm) v ∈ R → v = 0 := fun v hv => by
    refine hj.injective (Eq.trans ?_ h0.symm)
    by_contra h
    exact (hb (hu v)).2 ⟨hv, h⟩
  refine ⟨⟨u.trans c.symm, hj.continuous⟩, hj, h0, hz, ?_⟩
  by_cases hs : s ∈ R
  · refine Or.inr (Set.ext fun v => ⟨fun h e => h ?_, fun h hv => h (hz v hv)⟩)
    have e' : v = 0 := e
    subst e'
    show (u.trans c.symm) 0 ∈ R
    rw [h0]
    exact hs
  · refine Or.inl (eq_univ_of_forall fun v hv => hs ?_)
    have hv' : (u.trans c.symm) v ∈ R := hv
    rw [hz v hv', h0] at hv'
    exact hv'

private theorem homotopic_cast {x y x' y' : X} (hx : x' = x) (hy : y' = y) (β : Path x y)
    (δ : Path x' y') (h : (β.cast hx hy).Homotopic δ) :
    β.Homotopic (δ.cast hx.symm hy.symm) := by
  subst hx
  subst hy
  exact h

/-- Loops of a surface can be moved off a finite set. -/
private theorem surjective_map_of_finite_compl [T2Space X] [ChartedSpace Plane X] {Y : Type*}
    [TopologicalSpace Y] [PathConnectedSpace Y] {k : C(Y, X)} (hk : IsEmbedding k)
    (hR : (range k)ᶜ.Finite) (w : Y) : Surjective (FundamentalGroup.map k w) := by
  choose j hj j0 jR jB using exists_plane hR
  have ha : ∀ s, ∃ y : Y, k y ∈ range (j s) := fun s => by
    obtain ⟨v⟩ := (plane_sub _ (jB s)).1.nonempty
    obtain ⟨y, hy⟩ : j s v.1 ∈ range k := Classical.byContradiction fun h => v.2 h
    exact ⟨y, v.1, hy.symm⟩
  choose a ha using ha
  have q : ∀ s, Path (a s) w := fun s => PathConnectedSpace.somePath _ _
  have key : ∀ s (y y' : Y) (β : Path (k y) (k y')), (∀ t, β t ∈ range (j s)) →
      ∃ β' : Path y y', cl β = cl (β'.map k.continuous) := by
    intro s y y' β hβ
    have := (plane_sub _ (jB s)).1
    obtain ⟨v, hv⟩ : k y ∈ range (j s) := by
      have h := hβ 0
      rwa [β.source] at h
    obtain ⟨v', hv'⟩ : k y' ∈ range (j s) := by
      have h := hβ 1
      rwa [β.target] at h
    have hvB : v ∈ {v | j s v ∉ (range k)ᶜ} := fun h => h ⟨y, hv.symm⟩
    have hvB' : v' ∈ {v | j s v ∉ (range k)ᶜ} := fun h => h ⟨y', hv'.symm⟩
    let d : Path (⟨v, hvB⟩ : {v | j s v ∉ (range k)ᶜ}) ⟨v', hvB'⟩ :=
      PathConnectedSpace.somePath _ _
    let δ : Path v v' := d.map continuous_subtype_val
    obtain ⟨β₀, hβ₀⟩ := exists_lift (hj s).isEmbedding (u := v) (v := v') (β.cast hv hv') hβ
    have h1 : (β.cast hv hv').Homotopic (δ.map (j s).continuous) := by
      rw [← hβ₀]
      exact (SimplyConnectedSpace.paths_homotopic β₀ δ).map (j s)
    have h2 := homotopic_cast hv hv' β _ h1
    obtain ⟨β', hβ'⟩ := exists_lift hk ((δ.map (j s).continuous).cast hv.symm hv'.symm)
      (fun t => Classical.byContradiction fun h => (d t).2 h)
    exact ⟨β', by rw [hβ']; exact cl_eq h2⟩
  refine MonoidHom.range_eq_top.1 (eq_top_of_cover (FundamentalGroup.map k w).range
    (fun s => range (j s)) (fun s => range (j s)) (fun s => (hj s).isOpen_range)
    (fun s => Subset.rfl) (fun y => ⟨y, 0, j0 y⟩) (fun s => k (a s)) ?_
    (fun s => cl ((q s).map k.continuous)) ?_)
  · rintro s _ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := ha s
    show JoinedIn (range (j s)) (j s v) (k (a s))
    rw [← hv']
    exact ⟨(PathConnectedSpace.somePath v v').map (j s).continuous, fun t => ⟨_, rfl⟩⟩
  · intro i l z hz hz' β β' hβ hβ'
    have hmem : ∀ p : Path w w,
        gp (cl (p.map k.continuous)) ∈ (FundamentalGroup.map k w).range :=
      fun p => ⟨gp (cl p), rfl⟩
    by_cases hzk : z ∈ range k
    · obtain ⟨y, rfl⟩ := hzk
      obtain ⟨γ, e⟩ := key i _ _ β hβ
      obtain ⟨γ', e'⟩ := key l _ _ β' hβ'
      refine mem_of_eq ?_ (hmem ((q i).symm.trans (γ.trans (γ'.trans (q l)))))
      rw [e, e', cl_map_trans, cl_map_trans, cl_map_trans, cl_map_symm]
    · have hcen : ∀ s, z ∈ range (j s) → s = z := by
        rintro s ⟨v, hv⟩
        have h0 : v = 0 := jR s v (by rw [hv]; exact hzk)
        rw [h0, j0] at hv
        exact hv
      obtain rfl : i = l := (hcen i hz).trans (hcen l hz').symm
      obtain ⟨γ, e⟩ := key i _ _ (β.trans β') (trans_mem hβ hβ')
      rw [cl_trans] at e
      refine mem_of_eq ?_ (hmem ((q i).symm.trans (γ.trans (q i))))
      rw [cl_map_trans, cl_map_trans, cl_map_symm, ← e, Category.assoc]

/-- The complement of a finite set in a compact surface has a finitely generated group. -/
private theorem fg_of_finite_compl [CompactSpace X] [T2Space X] [ChartedSpace Plane X]
    (U : Opens X) (hR : (U : Set X)ᶜ.Finite) [PathConnectedSpace U] (x : U) :
    Group.FG (FundamentalGroup U x) := by
  have := ChartedSpace.locallyPathConnectedSpace Plane X
  choose j hj j0 jR jB using exists_plane hR
  obtain ⟨t, -, ht⟩ := (isCompact_univ (X := X)).elim_nhds_subcover
    (fun s => j s '' Metric.ball 0 1)
    (fun s _ => ((hj s).isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self one_pos, j0 s⟩)
  have : ∀ s : t, PathConnectedSpace {v | j s.1 v ∉ (U : Set X)ᶜ} :=
    fun s => (plane_sub _ (jB s.1)).1
  let k : ∀ s : t, C({v | j s.1 v ∉ (U : Set X)ᶜ}, U) := fun s =>
    ⟨fun v => ⟨j s.1 v.1, Classical.byContradiction fun h => v.2 h⟩,
      ((j s.1).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : ∀ s, IsEmbedding (k s) := fun s =>
    IsEmbedding.of_comp (k s).continuous continuous_subtype_val
      ((hj s.1).isEmbedding.comp IsEmbedding.subtypeVal)
  have hmem : ∀ (s : t) (u : U), u.1 ∈ range (j s.1) → u ∈ range (k s) := by
    rintro s u ⟨v, hv⟩
    exact ⟨⟨v, fun h => h (by rw [hv]; exact u.2)⟩, Subtype.ext hv⟩
  refine fg_of_cover (fun s : t => {v | j s.1 v ∉ (U : Set X)ᶜ}) k hk
    (fun s => (plane_sub _ (jB s.1)).2) (fun s => {u | u.1 ∈ j s.1 '' Metric.ball 0 1})
    (fun s => ((hj s.1).isOpenMap _ Metric.isOpen_ball).preimage continuous_subtype_val)
    (fun s u hu => hmem s u (image_subset_range _ _ hu)) ?_ ?_ x
  · intro u
    obtain ⟨s, hs, hu⟩ := mem_iUnion₂.1 (ht (mem_univ u.1))
    exact ⟨⟨s, hs⟩, hu⟩
  · intro s s'
    by_cases hss : s = s'
    · subst hss
      obtain ⟨b⟩ := (this s).nonempty
      refine ⟨{k s b}, finite_singleton _, fun z hz _ => ⟨_, rfl, ?_⟩⟩
      obtain ⟨v, rfl⟩ := hmem s z (image_subset_range _ _ hz)
      exact ⟨(PathConnectedSpace.somePath v b).map (k s).continuous,
        fun t => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
    · let N : Set X := range (j s.1) ∩ range (j s'.1)
      have hN : IsOpen N := (hj s.1).isOpen_range.inter (hj s'.1).isOpen_range
      have hNU : ∀ z ∈ N, z ∈ U := by
        rintro z ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩
        by_contra hz
        have h0 : v = 0 := jR s.1 v (by rw [hv]; exact hz)
        have h0' : v' = 0 := jR s'.1 v' (by rw [hv']; exact hz)
        rw [h0, j0] at hv
        rw [h0', j0] at hv'
        exact hss (Subtype.ext (hv.trans hv'.symm))
      have hK : IsCompact (j s.1 '' Metric.closedBall 0 1 ∩ j s'.1 '' Metric.closedBall 0 1) :=
        ((isCompact_closedBall 0 1).image (j s.1).continuous).inter
          ((isCompact_closedBall 0 1).image (j s'.1).continuous)
      have hop : ∀ z, IsOpen {y | JoinedIn N z y} := fun z => hN.pathComponentIn z
      obtain ⟨F, -, hF⟩ := hK.elim_nhds_subcover (fun z => {y | JoinedIn N z y})
        (fun z hz => (hop z).mem_nhds (JoinedIn.refl
          ⟨image_subset_range _ _ hz.1, image_subset_range _ _ hz.2⟩))
      refine ⟨Subtype.val ⁻¹' (F : Set X),
        F.finite_toSet.preimage Subtype.val_injective.injOn, fun z hz hz' => ?_⟩
      obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.1 (hF
        ⟨image_mono Metric.ball_subset_closedBall hz,
          image_mono Metric.ball_subset_closedBall hz'⟩)
      have hpz' : JoinedIn N p z.1 := hpz
      exact ⟨⟨p, hNU p hpz'.source_mem⟩, hp,
        (joinedIn_sub hNU (z := z) (p := ⟨p, hNU p hpz'.source_mem⟩) hpz'.symm).mono
          fun u hu => ⟨hmem s u hu.1, hmem s' u hu.2⟩⟩

private theorem contractibleSpace_square : ContractibleSpace (I × I) := by
  have : ContractibleSpace (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace ⟨(0, 0), by simp⟩
  let h : (I × I) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), mk_mem_prod p.1.2 p.2.2⟩
      invFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h.contractibleSpace

/-- The two ways around a square are homotopic. -/
private theorem cl_square (F : C(I × I, X)) {a b c d : X} (p : Path a b) (q : Path a c)
    (p' : Path c d) (q' : Path b d) (hp : ∀ s, p s = F (0, s)) (hq : ∀ t, q t = F (t, 0))
    (hp' : ∀ s, p' s = F (1, s)) (hq' : ∀ t, q' t = F (t, 1)) :
    cl p ≫ cl q' = cl q ≫ cl p' := by
  have := contractibleSpace_square
  obtain rfl : a = F (0, 0) := p.source.symm.trans (hp 0)
  obtain rfl : b = F (0, 1) := p.target.symm.trans (hp 1)
  obtain rfl : c = F (1, 0) := q.target.symm.trans (hq 1)
  obtain rfl : d = F (1, 1) := p'.target.symm.trans (hp' 1)
  let P : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  let Q : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let P' : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  let Q' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  have e1 : p = P.map F.continuous := Path.ext (funext hp)
  have e2 : q = Q.map F.continuous := Path.ext (funext hq)
  have e3 : p' = P'.map F.continuous := Path.ext (funext hp')
  have e4 : q' = Q'.map F.continuous := Path.ext (funext hq')
  rw [e1, e2, e3, e4]
  exact (cl_map_trans F.continuous P Q').symm.trans
    ((cl_eq ((SimplyConnectedSpace.paths_homotopic (P.trans Q') (Q.trans P')).map F)).trans
      (cl_map_trans F.continuous Q P'))

/-- Loops can be moved along a deformation into a piece. -/
private theorem surjective_map_of_deformation {Y : Type*} [TopologicalSpace Y] (k : C(Y, X))
    (K : C(I × X, X)) (r : C(X, Y)) (k0 : ∀ z, K (0, z) = z) (k1 : ∀ z, K (1, z) = k (r z))
    (w : Y) (δ : Path w (r (k w))) (hδ : ∀ t, k (δ t) = K (t, k w)) :
    Surjective (FundamentalGroup.map k w) := by
  intro b
  obtain ⟨α, rfl⟩ := gp_surj b
  obtain ⟨γ, rfl⟩ := cl_surj α
  have sq := cl_square (K.comp ⟨fun p : I × I => (p.1, γ p.2), by fun_prop⟩) γ
    (δ.map k.continuous) ((γ.map r.continuous).map k.continuous) (δ.map k.continuous)
    (fun s => (k0 (γ s)).symm)
    (fun t => (hδ t).trans (congrArg (fun z => K (t, z)) γ.source.symm))
    (fun s => (k1 (γ s)).symm)
    (fun t => (hδ t).trans (congrArg (fun z => K (t, z)) γ.target.symm))
  have h : cl ((δ.trans ((γ.map r.continuous).trans δ.symm)).map k.continuous) = cl γ := by
    rw [cl_map_trans, cl_map_trans, cl_map_symm, ← Category.assoc, ← sq, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  exact ⟨gp (cl (δ.trans ((γ.map r.continuous).trans δ.symm))), congrArg gp h⟩

end Loops

section Orbit

variable {X : Type*} (f : X → X) {R : Set X} {q : X}

/-- An injective map of a finite set into itself has every orbit periodic. -/
theorem image_orbit_eq (hf : Injective f) (hR : R.Finite) (hfR : f '' R = R) (hq : q ∈ R) :
    range (fun k => f^[k] q) ⊆ R ∧
      f '' range (fun k => f^[k] q) = range (fun k => f^[k] q) ∧
      ∀ a ∈ range (fun k => f^[k] q), ∃ k, f^[k] a = q := by
  have hmaps : MapsTo f R R := fun x hx => hfR.subset (mem_image_of_mem f hx)
  obtain ⟨a, -, b, -, hab, h⟩ := infinite_univ.exists_lt_map_eq_of_mapsTo
    (f := fun k : ℕ => f^[k] q) (fun k _ => hmaps.iterate k hq) hR
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hL : f^[L + 1] q = q := (hf.iterate a) <| by
    rw [← iterate_add_apply, ← add_assoc]
    exact h.symm
  have hmul : ∀ d, f^[d * (L + 1)] q = q := fun d => by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.succ_mul, iterate_add_apply, hL, ih]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hmaps.iterate k hq
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, iterate_succ_apply' f k q⟩
    · rintro _ ⟨k, rfl⟩
      refine ⟨_, ⟨k + L, rfl⟩, ?_⟩
      show f (f^[k + L] q) = f^[k] q
      rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, add_assoc, iterate_add_apply, hL]
  · rintro _ ⟨k, rfl⟩
    refine ⟨k * L, ?_⟩
    show f^[k * L] (f^[k] q) = q
    rw [← iterate_add_apply, ← Nat.mul_succ, hmul]

end Orbit

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {o : Manifold.Orientation (𝓡 2) S}
  {ι : S → Sbar} {g : ℕ}

omit [IsManifold (𝓡 2) 1 S] in
/-- The complement of a finite set in a closed surface is path connected with finitely generated
fundamental groups. -/
theorem pathConnectedSpace_and_fg (hS : IsPuncturedSurface ι g 0) {U : Opens S}
    (hfin : (U : Set S)ᶜ.Finite) :
    PathConnectedSpace U ∧ ∀ x : U, Group.FG (FundamentalGroup U x) := by
  have h := (hS.comp_val hfin).isOfType
  have := h.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) U
  have hpc : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hS.isOfType.t2Space
  have : CompactSpace S := by
    obtain ⟨D, P, -, -, -, hP, ⟨f⟩⟩ := hS.isOfType
    have hP0 : P = ∅ := Finset.card_eq_zero.1 (by simpa using hP)
    subst hP0
    have : CompactSpace (standard g) := by
      exact isCompact_iff_compactSpace.1 (isCompact_standard g)
    have hu : ((⋃ j, D j '' Metric.ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = univ := by simp
    have : CompactSpace ↥((⋃ j, D j '' Metric.ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ :=
      isCompact_iff_compactSpace.1 (by rw [hu]; exact isCompact_univ)
    exact f.symm.compactSpace
  exact ⟨hpc, fun x => fg_of_finite_compl U hfin x⟩

omit [IsManifold (𝓡 2) 1 S] in
/-- Growth passes to the complement of a smaller invariant set of the same homeomorphism. -/
theorem loopGrowthLE_of_subset (hS : IsPuncturedSurface ι g 0) (φ : S ≃ₜ S) {U U₁ : Opens S}
    (hfin : (U : Set S)ᶜ.Finite) (hle : U ≤ U₁) (φ' : U ≃ₜ U) (hφ' : ∀ x : U, (φ' x : S) = φ x)
    (φ₁ : U₁ ≃ₜ U₁) (hφ₁ : ∀ x : U₁, (φ₁ x : S) = φ x) {r : ℝ} (hr : φ'.LoopGrowthLE r) :
    φ₁.LoopGrowthLE r := by
  have hfin₁ : (U₁ : Set S)ᶜ.Finite := hfin.subset (compl_subset_compl.2 hle)
  obtain ⟨hpc, hfg⟩ := pathConnectedSpace_and_fg hS hfin
  have := (pathConnectedSpace_and_fg hS hfin₁).1
  have := hS.isOfType.t2Space
  obtain ⟨w⟩ : Nonempty U := hpc.nonempty
  let k : C(U, U₁) := ContinuousMap.inclusion hle
  have : Group.FG (FundamentalGroup U ((ContinuousMap.id U) w)) := hfg w
  refine hr.of_semiconj (i := ContinuousMap.id U) (k := k) (w := w) (ω := φ') (.refl _) ?_ ?_
  · rw [show ((φ₁ : C(U₁, U₁)).comp (k.comp (ContinuousMap.id U))) =
      (k.comp (ContinuousMap.id U)).comp (φ' : C(U, U)) from
        ContinuousMap.ext fun x => Subtype.ext ((hφ₁ _).trans (hφ' x).symm)]
  · exact surjective_map_of_finite_compl (k := k.comp (ContinuousMap.id U))
      (IsEmbedding.of_comp (k.comp (ContinuousMap.id U)).continuous continuous_subtype_val
        IsEmbedding.subtypeVal)
      ((hfin.preimage Subtype.val_injective.injOn).subset
        fun x hx hxU => hx ⟨⟨x.1, hxU⟩, rfl⟩) w

omit [IsManifold (𝓡 2) 1 S] in
/-- Growth passes to a shorter orbit: the maps agree on a piece into which its complement
deforms. -/
theorem loopGrowthLE_of_deformation (hS : IsPuncturedSurface ι g 0) (φ ψ : S ≃ₜ S)
    {U U₁ : Opens S} (hfin : (U : Set S)ᶜ.Finite) (hle : U ≤ U₁) (φ' : U ≃ₜ U)
    (hφ' : ∀ x : U, (φ' x : S) = φ x) (ψ' : U₁ ≃ₜ U₁) (hψ' : ∀ x : U₁, (ψ' x : S) = ψ x)
    {G : I → S ≃ₜ S} (hG : Continuous fun p : I × S => G p.1 p.2) (g0 : G 0 = Homeomorph.refl S)
    (gU : ∀ t, ∀ x ∉ U, G t x = x) {V : Set S} (hVU : V ⊆ U) (hV : φ.trans (G 1) '' V = V)
    (heq : EqOn ψ (φ.trans (G 1)) V) (K : C(I × U₁, U₁)) (k0 : ∀ z, K (0, z) = z)
    (k1 : ∀ z, (K (1, z) : S) ∈ V) (ks : ∀ t (z : U₁), (z : S) ∈ V → (K (t, z) : S) ∈ V)
    {r : ℝ} (hr : φ'.LoopGrowthLE r) : ψ'.LoopGrowthLE r := by
  have hfin₁ : (U₁ : Set S)ᶜ.Finite := hfin.subset (compl_subset_compl.2 hle)
  obtain ⟨hpc, hfg⟩ := pathConnectedSpace_and_fg hS hfin
  have hpc₁ := (pathConnectedSpace_and_fg hS hfin₁).1
  let i : C(V, U) := ContinuousMap.inclusion hVU
  let k : C(U, U₁) := ContinuousMap.inclusion hle
  let e : ContinuousMap.HomotopyEquiv V U₁ :=
    { toFun := k.comp i
      invFun := ⟨fun z => ⟨K (1, z), k1 z⟩, by fun_prop⟩
      left_inv := .symm ⟨
        { toFun := fun p => ⟨K (p.1, k (i p.2)), ks p.1 _ p.2.2⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun v => Subtype.ext <| show (K (0, k (i v)) : S) = v.1 by rw [k0]; rfl
          map_one_left := fun v => rfl }⟩
      right_inv := .symm ⟨
        { toFun := K
          map_zero_left := k0
          map_one_left := fun z => rfl }⟩ }
  have : PathConnectedSpace V := by
    obtain ⟨z⟩ := hpc₁.nonempty
    have hj : ∀ v : V, Joined (e.invFun (k (i v))) v := fun v => Joined.symm ⟨
      { toFun := fun t => ⟨K (t, k (i v)), ks t _ v.2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext <| show (K (0, k (i v)) : S) = v.1 by rw [k0]; rfl
        target' := rfl }⟩
    exact ⟨⟨e.invFun z⟩, fun v v' => (hj v).symm.trans
      ((Joined.map (PathConnectedSpace.joined _ _) e.invFun.continuous).trans (hj v'))⟩
  obtain ⟨w⟩ : Nonempty V := PathConnectedSpace.nonempty
  let ω : V ≃ₜ V := (φ.trans (G 1)).subtype fun x => by
    conv_rhs => rw [← hV, (φ.trans (G 1)).injective.mem_set_image]
  have hGU : ∀ t, ∀ x ∈ U, G t x ∈ U := fun t x hx => by
    by_contra h
    exact h (by rwa [(G t).injective (gU t _ h)])
  have : Group.FG (FundamentalGroup U (i w)) := hfg _
  refine hr.of_semiconj (i := i) (k := k) (w := w) (ω := ω) ⟨
    { toFun := fun p => ⟨G p.1 (φ p.2.1), hGU _ _ (hφ' (i p.2) ▸ (φ' (i p.2)).2)⟩
      continuous_toFun := (hG.comp (continuous_fst.prodMk (φ.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun v => Subtype.ext ?_
      map_one_left := fun v => rfl }⟩ ?_ ?_
  · show G 0 (φ v.1) = (φ' (i v) : S)
    rw [g0, hφ']
    rfl
  · rw [show ((ψ' : C(U₁, U₁)).comp (k.comp i)) = (k.comp i).comp (ω : C(V, V)) from
      ContinuousMap.ext fun v => Subtype.ext ((hψ' _).trans (heq v.2))]
  · let δ : Path w (e.invFun ((k.comp i) w)) :=
      { toFun := fun t => ⟨K (t, k (i w)), ks t _ w.2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext <| show (K (0, k (i w)) : S) = w.1 by rw [k0]; rfl
        target' := rfl }
    exact surjective_map_of_deformation (k.comp i) K e.invFun k0 (fun z => rfl) w δ
      (fun t => rfl)

/-- **Descent.**  A class reducible off a finite invariant set is reducible, or some member of it
keeps a smaller such set off which loops grow no faster. -/
theorem isReducibleClass_or_exists_fewer (hS : IsPuncturedSurface ι g 0) (hg : 1 ≤ g)
    (φ : homeoGroup o (∅ : Set S)) {U : Opens S} (hfin : (U : Set S)ᶜ.Finite)
    (hne : (U : Set S)ᶜ.Nonempty) (hφ : φ.1 '' (U : Set S)ᶜ = (U : Set S)ᶜ)
    (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U)) (hφ' : ∀ x : U, (φ'.1 x : S) = φ.1 x)
    (hred : IsReducibleClass (QuotientGroup.mk φ' : HomeoMod (o.restrictOpens U) (∅ : Set U))) :
    IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) ∨
      ∃ (ψ : homeoGroup o (∅ : Set S)) (U₁ : Opens S)
        (ψ' : homeoGroup (o.restrictOpens U₁) (∅ : Set U₁)),
        (QuotientGroup.mk ψ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ ∧
        (U₁ : Set S)ᶜ.Nonempty ∧ (U₁ : Set S)ᶜ.Finite ∧
        (U₁ : Set S)ᶜ.ncard < (U : Set S)ᶜ.ncard ∧
        ψ.1 '' (U₁ : Set S)ᶜ = (U₁ : Set S)ᶜ ∧ (∀ x : U₁, (ψ'.1 x : S) = ψ.1 x) ∧
        ∀ r, φ'.1.LoopGrowthLE r → ψ'.1.LoopGrowthLE r := by
  have := hS.isOfType.t2Space
  have := hS.isOfType.connectedSpace
  set Q : Set S := (U : Set S)ᶜ with hQdef
  have hQU : ∀ x, x ∈ Qᶜ ↔ x ∈ U := fun x => not_not
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hsub, hinv, hback⟩ := image_orbit_eq φ.1 φ.1.injective hfin hφ hq
  by_cases hall : range (fun k => φ.1^[k] q) = Q
  swap
  · -- one orbit will do
    refine Or.inr ?_
    let U₁ : Opens S := ⟨(range fun k => φ.1^[k] q)ᶜ, (hfin.subset hsub).isClosed.isOpen_compl⟩
    have hc : (U₁ : Set S)ᶜ = range fun k => φ.1^[k] q := compl_compl _
    have hfin₁ : (U₁ : Set S)ᶜ.Finite := hc ▸ hfin.subset hsub
    obtain ⟨φ₁, hφ₁⟩ := exists_homeoGroup_restrict hS hfin₁ φ (by rw [hc, hinv])
    exact ⟨φ, U₁, φ₁, rfl, hc ▸ range_nonempty _, hfin₁,
      hc ▸ ncard_lt_ncard (hsub.ssubset_of_ne hall) hfin, by rw [hc, hinv], hφ₁, fun r hr =>
        loopGrowthLE_of_subset hS φ.1 hfin (show U ≤ U₁ from fun x hx hxr => hsub hxr hx) φ'.1 hφ'
          φ₁.1 hφ₁ hr⟩
  -- the set is one orbit
  have horb : ∀ a ∈ Q, ∀ b ∈ Q, ∃ k, φ.1^[k] a = b := fun a ha b hb => by
    obtain ⟨i, hi⟩ := hback a (hall.symm ▸ ha)
    obtain ⟨j, rfl⟩ := hall.symm.subset hb
    exact ⟨j + i, (iterate_add_apply _ _ _ _).trans (congrArg _ hi)⟩
  obtain ⟨ψ₀, hψ₀, 𝒞, h𝒞, hiso⟩ := hred
  have hh : ContinuousMap.Homotopic (φ'.1 : C(U, U)) (ψ₀.1 : C(U, U)) := by
    obtain ⟨F⟩ := HomeoMod.mk_eq_mk_iff.1 hψ₀.symm
    exact ⟨F.toHomotopy⟩
  let e : U ≃ₜ ↥Qᶜ := Homeomorph.setCongr (compl_compl (U : Set S)).symm
  let c : (U ≃ₜ U) → (↥Qᶜ ≃ₜ ↥Qᶜ) := fun f => (e.symm.trans f).trans e
  rcases isReducibleClass_or_hasSmallerOrbit hS hg φ hfin hφ horb
    (h𝒞.image_homeomorph e) (c φ'.1) (fun z => hφ' (e.symm z)) (c ψ₀.1)
    (((ContinuousMap.Homotopic.refl (e : C(U, ↥Qᶜ))).comp hh).comp
      (.refl (e.symm : C(↥Qᶜ, U))))
    (by
      have := hiso.image e
      rw [← image_sUnion, ← image_comp]
      rw [← image_comp] at this
      convert this using 1
      exact image_congr fun z _ => congrArg e (congrArg ψ₀.1 (e.symm_apply_apply z))) with h | h
  · exact Or.inl h
  obtain ⟨G, G₂, Q₂, V, ⟨hG, g0, gQ⟩, ⟨hG₂, g₂0⟩, ⟨hsub₂, hne₂, hlt, hQ₂, -⟩,
    ⟨-, hVQ, hψV, heq⟩, K, k0, k1, ks⟩ := h
  refine Or.inr ?_
  have hisoψ : Homeomorph.IsotopicThrough ⊤ φ.1 (φ.1.trans (G₂ 1)) := by
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => G₂ p.1 (φ.1 p.2),
      hG₂.comp (continuous_fst.prodMk (φ.1.continuous.comp continuous_snd))⟩, fun x => ?_,
      fun x => rfl, fun t => ⟨φ.1.trans (G₂ t), Subgroup.mem_top _, fun x => rfl⟩⟩
    show G₂ 0 (φ.1 x) = φ.1 x
    rw [g₂0]
    rfl
  obtain ⟨hmem, hclass⟩ := exists_mem_homeoGroup_of_isotopic φ hisoψ
  let U₁ : Opens S := ⟨Q₂ᶜ, (hfin.subset hsub₂).isClosed.isOpen_compl⟩
  have hc : (U₁ : Set S)ᶜ = Q₂ := compl_compl _
  have hfin₁ : (U₁ : Set S)ᶜ.Finite := hc ▸ hfin.subset hsub₂
  obtain ⟨ψ', hψ'⟩ := exists_homeoGroup_restrict hS hfin₁ ⟨_, hmem⟩ (by rw [hc]; exact hQ₂)
  exact ⟨⟨_, hmem⟩, U₁, ψ', hclass, hc ▸ hne₂, hfin₁, hc ▸ hlt, by rw [hc]; exact hQ₂, hψ',
    fun r hr => loopGrowthLE_of_deformation hS φ.1 (φ.1.trans (G₂ 1)) hfin
      (show U ≤ U₁ from fun x hx hxQ => hsub₂ hxQ hx) φ'.1 hφ' ψ'.1 hψ' hG g0
      (fun t x hx => gQ t x hx)
      (fun x hx => (hQU x).1 (hVQ hx)) hψV heq K k0 k1 ks hr⟩

end Surface
