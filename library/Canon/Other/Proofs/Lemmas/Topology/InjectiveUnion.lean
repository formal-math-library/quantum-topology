import Canon.Other.Proofs.Lemmas.Topology.GaugeMonodromy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Subpath

/-!
# Injectivity on fundamental groups in a union of two open sets

Let two open sets cover a space in which every point has small simply connected open
neighbourhoods. If at every point of the intersection the fundamental group of the intersection
maps injectively into those of both sets, then those of both sets map injectively into that of the
space. This is the injectivity part of the theorem of van Kampen for amalgamated products and
HNN extensions, for any number of components of the intersection.

Both groupoids act freely on one large set, in the same way along paths of the intersection: over a
component of the intersection each free action of its fundamental group is a sum of regular ones.
The two actions are then the gauges of a monodromy on the whole space.

## Main results

* `Canon.exists_extension_of_transports`: compatible transports on the members of an open cover
  extend to a value of the paths of the space.
* `Canon.eq_one_of_transports`: compatible transports on the members of an open cover are trivial
  on loops that are null-homotopic in the space.
* `Canon.fundamentalGroup_map_injective_of_union`: the union of two open sets.
* `Canon.fundamentalGroup_map_injective_of_bijective_inter`: a piece glued to one that has the
  fundamental group of the intersection.
* `Canon.fundamentalGroup_map_injective_of_homotopic`: homotopic maps are injective on fundamental
  groups together.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {X : Type u} [TopologicalSpace X]

open Path.Homotopic.Quotient (mk mk_trans mk_map trans_assoc trans_symm symm_trans refl_trans
  trans_refl)

/-- A map is injective on fundamental groups when only the trivial class maps to the trivial one. -/
theorem fundamentalGroup_map_injective_iff {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    Function.Injective (FundamentalGroup.map f x) ↔
      ∀ q : Path.Homotopic.Quotient x x, q.map f = .refl (f x) → q = .refl x :=
  injective_iff_map_eq_one _

/-- Homotopic maps are injective on fundamental groups together. -/
theorem fundamentalGroup_map_injective_of_homotopic {Y : Type*} [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) {x : X} (hf : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map g x) := by
  rw [fundamentalGroup_map_injective_iff] at hf ⊢
  obtain ⟨F⟩ := h
  intro q hq
  refine hf q ?_
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F γ)
  simp only [mk_trans, mk_map, hq, trans_refl] at h
  calc (mk γ).map f = ((mk γ).map f).trans ((mk (F.evalAt x)).trans (mk (F.evalAt x)).symm) := by
        rw [trans_symm, trans_refl]
    _ = .refl (f x) := by rw [← trans_assoc, h, trans_symm]

/-- If a composite is injective on fundamental groups, so is the map applied first. -/
theorem fundamentalGroup_map_injective_of_comp {Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] {f : C(X, Y)} {g : C(Y, W)} {x : X}
    (h : Function.Injective (FundamentalGroup.map (g.comp f) x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  rw [fundamentalGroup_map_injective_iff] at h ⊢
  intro q hq
  refine h q ?_
  rw [Path.Homotopic.Quotient.map_comp, hq]
  rfl

/-- The identity is injective on fundamental groups. -/
theorem fundamentalGroup_map_id_injective (x : X) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.id X) x) := by
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  exact hq

/-- A path whose values lie in a set, as a path in that set. -/
def pathInSet {S : Set X} {a b : S} (γ : Path (a : X) b) (h : ∀ t, γ t ∈ S) : Path a b where
  toFun t := ⟨γ t, h t⟩
  continuous_toFun := γ.continuous.subtype_mk h
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

section Transports

variable {κ G : Type*} [Group G]

/-- Compatible transports on the members of an open cover extend to a value of the paths of the
space that is multiplicative for concatenation. -/
theorem exists_extension_of_transports {A : κ → Set X} (hA : ∀ k, IsOpen (A k))
    (hcov : ∀ x, ∃ k, x ∈ A k)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (θ : ∀ k ⦃x y : A k⦄, Path.Homotopic.Quotient x y → G)
    (htrans : ∀ k (x y z : A k) (q : Path.Homotopic.Quotient x y)
      (r : Path.Homotopic.Quotient y z),
      θ k (q.trans r) = θ k q * θ k r)
    (hcompat : ∀ k l (a b : A k) (a' b' : A l) (γ : Path a b) (δ : Path a' b'),
      (∀ t, (γ t : X) = δ t) → θ k (mk γ) = θ l (mk δ)) :
    ∃ Φ : ∀ {x y : X}, Path.Homotopic.Quotient x y → G,
      (∀ {x y z : X} (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z),
        Φ (q.trans r) = Φ q * Φ r) ∧
      ∀ k (x y : A k) (γ : Path x y), Φ (mk (γ.map continuous_subtype_val)) = θ k (mk γ) := by
  classical
  let ι := {i : κ × X × Set X // IsOpen i.2.2 ∧ i.2.1 ∈ i.2.2 ∧ i.2.2 ⊆ A i.1 ∧
    SimplyConnectedSpace i.2.2}
  let g : ι → X → G := fun i y => if hy : y ∈ i.1.2.2 then
      have := i.2.2.2.2
      θ i.1.1 (mk ((PathConnectedSpace.somePath (⟨i.1.2.1, i.2.2.1⟩ : i.1.2.2) ⟨y, hy⟩).map
        (continuous_inclusion i.2.2.2.1)))
    else 1
  have hgauge : ∀ (i : ι) (a b : A i.1.1) (η : Path a b), (∀ t, (η t : X) ∈ i.1.2.2) →
      g i b = g i a * θ i.1.1 (mk η) := by
    rintro ⟨⟨k, c, N⟩, hN, hc, hNA, hs⟩ a b η hη
    have ha : (a : X) ∈ N := η.source ▸ hη 0
    have hb : (b : X) ∈ N := η.target ▸ hη 1
    let η' : Path (⟨a, ha⟩ : N) ⟨b, hb⟩ :=
      pathInSet ((η.map continuous_subtype_val).cast rfl rfl) hη
    have e := Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath (⟨c, hc⟩ : N) ⟨b, hb⟩)
      ((PathConnectedSpace.somePath (⟨c, hc⟩ : N) ⟨a, ha⟩).trans η')).map
        ⟨Set.inclusion hNA, continuous_inclusion hNA⟩)
    have e' : η'.map (continuous_inclusion hNA) = η := by ext t; rfl
    simp only [g, dif_pos ha, dif_pos hb]
    refine (congrArg (θ k (x := ⟨c, hNA hc⟩) (y := b)) e).trans ?_
    rw [Path.map_trans, mk_trans, htrans]
    exact congrArg (fun p => θ k _ * θ k (mk p)) e'
  let L : LocalGauges X G ι :=
    { baseSet := fun i => i.1.2.2
      isOpen_baseSet := fun i => i.2.1
      exists_mem := fun y => by
        obtain ⟨k, hk⟩ := hcov y
        obtain ⟨N, hN, hyN, hNA, hs⟩ := hnice y _ ((hA k).mem_nhds hk)
        exact ⟨⟨(k, y, N), hN, hyN, hNA, hs⟩, hyN⟩
      gauge := g
      eventually_eq := fun i j y hy => by
        obtain ⟨N, hN, hyN, hNij, hs⟩ :=
          hnice y _ ((i.2.1.inter j.2.1).mem_nhds hy)
        filter_upwards [hN.mem_nhds hyN] with y' hy'
        let s := PathConnectedSpace.somePath (⟨y, hyN⟩ : N) ⟨y', hy'⟩
        have hi : N ⊆ A i.1.1 := fun z hz => i.2.2.2.1 (hNij hz).1
        have hj : N ⊆ A j.1.1 := fun z hz => j.2.2.2.1 (hNij hz).2
        have ei := hgauge i _ _ (s.map (continuous_inclusion hi)) fun t => (hNij (s t).2).1
        have ej := hgauge j _ _ (s.map (continuous_inclusion hj)) fun t => (hNij (s t).2).2
        have := hcompat _ _ _ _ _ _ (s.map (continuous_inclusion hi))
          (s.map (continuous_inclusion hj)) fun t => rfl
        rw [ei, ej, this, mul_inv_rev, mul_assoc, mul_inv_cancel_left] }
  refine ⟨fun q => L.holonomy q, fun q r => L.holonomy_trans q r, fun k x y γ => ?_⟩
  have hrefl : ∀ y : A k, θ k (Path.Homotopic.Quotient.refl y) = 1 := fun y => by
    have := htrans k y y y (.refl y) (.refl y)
    rwa [refl_trans, left_eq_mul] at this
  let φ : I → G := fun t => θ k (mk (γ.subpath 0 t))
  have hφ : L.IsParallel (γ.map continuous_subtype_val) φ := by
    intro s
    obtain ⟨N, hN, hsN, hNA, hs⟩ := hnice (γ s : X) _ ((hA k).mem_nhds (γ s).2)
    refine ⟨⟨(k, (γ s : X), N), hN, hsN, hNA, hs⟩, hsN, ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hN.preimage (continuous_subtype_val.comp γ.continuous)).mem_nhds hsN)
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    have hN' : ∀ u, (γ.subpath s t u : X) ∈ N := fun u => by
      obtain ⟨v, hv, e⟩ : γ.subpath s t u ∈ γ '' uIcc s t :=
        γ.range_subpath s t ▸ mem_range_self u
      rw [← e]
      refine hball (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht)))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc (show (v : ℝ) ∈ uIcc (s : ℝ) t by
        rcases le_total s t with hst | hst
        · rw [uIcc_of_le hst] at hv
          rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)]
          exact hv
        · rw [uIcc_of_ge hst] at hv
          rw [uIcc_of_ge (show (t : ℝ) ≤ s from hst)]
          exact hv)
    have e := hgauge ⟨(k, (γ s : X), N), hN, hsN, hNA, hs⟩ _ _ (γ.subpath s t) hN'
    have e' : φ t = φ s * θ k (mk (γ.subpath s t)) := by
      rw [← htrans, ← mk_trans]
      exact congrArg (θ k (x := γ 0) (y := γ t))
        (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩).symm
    show φ t * (g _ (γ t : X))⁻¹ = φ s * (g _ (γ s : X))⁻¹
    rw [e', e, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have h1 := L.eq_mul_holonomy hφ
  have h0 : φ 0 = 1 := by
    simp only [φ, Path.subpath_self]
    exact hrefl _
  rw [h0, one_mul] at h1
  refine h1.symm.trans ?_
  exact hcompat k k _ _ _ _ (γ.subpath 0 1) γ fun t => by simp

/-- Compatible transports on the members of an open cover are trivial on loops that are
null-homotopic in the space. -/
theorem eq_one_of_transports {A : κ → Set X} (hA : ∀ k, IsOpen (A k))
    (hcov : ∀ x, ∃ k, x ∈ A k)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (θ : ∀ k ⦃x y : A k⦄, Path.Homotopic.Quotient x y → G)
    (htrans : ∀ k (x y z : A k) (q : Path.Homotopic.Quotient x y)
      (r : Path.Homotopic.Quotient y z),
      θ k (q.trans r) = θ k q * θ k r)
    (hcompat : ∀ k l (a b : A k) (a' b' : A l) (γ : Path a b) (δ : Path a' b'),
      (∀ t, (γ t : X) = δ t) → θ k (mk γ) = θ l (mk δ))
    {k : κ} {x : A k} (γ : Path x x)
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (x : X))) :
    θ k (mk γ) = 1 := by
  obtain ⟨Φ, hΦ, hext⟩ := exists_extension_of_transports hA hcov hnice θ htrans hcompat
  have h1 := hΦ (Path.Homotopic.Quotient.refl (x : X)) (Path.Homotopic.Quotient.refl (x : X))
  rw [refl_trans, left_eq_mul] at h1
  rw [← hext, Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.mk_refl, h1]

end Transports

section Faithful

variable {U V : Type u} [TopologicalSpace U] [TopologicalSpace V] {Z : Type u}

/-- The classes of paths that end at a point. -/
abbrev PathsTo (v : V) : Type u := Σ a : V, Path.Homotopic.Quotient a v

/-- A path moves the classes of paths that end at its start to its end. -/
def pathsShift {v w : V} (q : Path.Homotopic.Quotient v w) : PathsTo v ≃ PathsTo w :=
  Equiv.sigmaCongrRight fun a =>
    { toFun := fun p => p.trans q
      invFun := fun p => p.trans q.symm
      left_inv := fun p => show (p.trans q).trans q.symm = p by
        rw [trans_assoc, trans_symm, trans_refl]
      right_inv := fun p => show (p.trans q.symm).trans q = p by
        rw [trans_assoc, symm_trans, trans_refl] }

/-- Composite paths move in two steps. -/
theorem pathsShift_trans {u v w : V} (q : Path.Homotopic.Quotient u v)
    (r : Path.Homotopic.Quotient v w) (p : PathsTo u) :
    pathsShift (q.trans r) p = pathsShift r (pathsShift q p) :=
  Sigma.ext rfl (heq_of_eq (trans_assoc _ _ _).symm)

/-- The constant path moves nothing. -/
theorem pathsShift_refl {v : V} (p : PathsTo v) :
    pathsShift (Path.Homotopic.Quotient.refl v) p = p :=
  Sigma.ext rfl (heq_of_eq (trans_refl _))

/-- A path that moves a class nowhere is null-homotopic. -/
theorem eq_refl_of_pathsShift_eq {v : V} {q : Path.Homotopic.Quotient v v} {p : PathsTo v}
    (h : pathsShift q p = p) : q = .refl v := by
  obtain ⟨a, p⟩ := p
  have : p.trans q = p := eq_of_heq (Sigma.ext_iff.1 h).2
  calc q = (p.symm.trans p).trans q := by rw [symm_trans, refl_trans]
    _ = .refl v := by rw [trans_assoc, this, symm_trans]

/-- The permutation of `Z` by which a path acts, given how `Z` reads at each point. -/
def pathPerm (d : ∀ v : V, PathsTo v × Z ≃ Z) {v w : V} (q : Path.Homotopic.Quotient v w) :
    (Equiv.Perm Z)ᵐᵒᵖ :=
  .op ((d v).symm.trans (((pathsShift q).prodCongr (Equiv.refl Z)).trans (d w)))

/-- Concatenation becomes the product. -/
theorem pathPerm_trans (d : ∀ v : V, PathsTo v × Z ≃ Z) {u v w : V}
    (q : Path.Homotopic.Quotient u v)
    (r : Path.Homotopic.Quotient v w) : pathPerm d (q.trans r) = pathPerm d q * pathPerm d r := by
  refine MulOpposite.unop_injective (Equiv.ext fun z => ?_)
  simp [pathPerm, Prod.map, pathsShift_trans]

/-- The action is free. -/
theorem eq_refl_of_pathPerm_eq_one [Nonempty Z] (d : ∀ v : V, PathsTo v × Z ≃ Z) {v : V}
    {q : Path.Homotopic.Quotient v v} (h : pathPerm d q = 1) : q = .refl v := by
  have := Equiv.congr_fun (congrArg MulOpposite.unop h)
    (d v (⟨v, .refl v⟩, Classical.arbitrary Z))
  simp [pathPerm] at this
  exact eq_refl_of_pathsShift_eq this

variable [Infinite Z]

/-- A non-empty set no larger than an infinite one is absorbed by it. -/
theorem nonempty_prod_equiv {W : Type u} [Nonempty W] (h : Cardinal.mk W ≤ Cardinal.mk Z) :
    Nonempty (W × Z ≃ Z) :=
  Cardinal.eq.1 (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mul_eq_right (Cardinal.aleph0_le_mk Z) h (Cardinal.mk_ne_zero W)])

variable {R : Set U}

/-- The classes of paths from the chosen points that end at a point. -/
abbrev RootedPaths (R : Set U) (x : U) : Type u := {p : PathsTo x // p.1 ∈ R}

/-- Paths keep the chosen starting point. -/
def rootedShift {x y : U} (q : Path.Homotopic.Quotient x y) : RootedPaths R x ≃ RootedPaths R y :=
  (pathsShift q).subtypeEquiv fun _ => Iff.rfl

/-- A subset injective on fundamental groups: the classes of paths to its points in the larger
space are copies of those in the subset. -/
theorem exists_rootedEquiv (j : C(U, V))
    (hj : ∀ (a : U) (q : Path.Homotopic.Quotient a a), q.map j = .refl (j a) → q = .refl a)
    (hR : ∀ x, ∃! a, a ∈ R ∧ Joined a x)
    (hZ : ∀ v : V, Cardinal.mk (PathsTo v) ≤ Cardinal.mk Z) :
    ∃ Φ : ∀ x : U, RootedPaths R x × Z ≃ PathsTo (j x) × Z,
      ∀ (x y : U) (q : Path.Homotopic.Quotient x y) p,
      Φ y (rootedShift q p.1, p.2) = (pathsShift (q.map j) (Φ x p).1, (Φ x p).2) := by
  classical
  have hmap : ∀ {a b c : U} (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c),
      (q.trans r).map j = (q.map j).trans (r.map j) := by
    intro a b c q r
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    induction r using Path.Homotopic.Quotient.ind with | mk δ =>
    simp only [← mk_trans, ← mk_map, Path.map_trans]
  have hmap₀ : ∀ a : U, (Path.Homotopic.Quotient.refl a).map j = .refl (j a) := fun a => rfl
  let s : ∀ a : U, Setoid (PathsTo (j a)) := fun a =>
    { r := fun p p' => ∃ h : Path.Homotopic.Quotient a a, pathsShift (h.map j) p = p'
      iseqv :=
        { refl := fun p => ⟨.refl a, by rw [hmap₀, pathsShift_refl]⟩
          symm := fun {p p'} ⟨h, hp⟩ => ⟨h.symm, by
            rw [← hp, ← pathsShift_trans, ← hmap, trans_symm, hmap₀, pathsShift_refl]⟩
          trans := fun {p p' p''} ⟨h, hp⟩ ⟨h', hp'⟩ => ⟨h.trans h', by
            rw [hmap, pathsShift_trans, hp, hp']⟩ } }
  have hη : ∀ a : U, Nonempty (Quotient (s a) × Z ≃ Z) := fun a =>
    have : Nonempty (Quotient (s a)) := ⟨⟦⟨j a, .refl _⟩⟧⟩
    nonempty_prod_equiv (Cardinal.mk_quotient_le.trans (hZ _))
  let η := fun a => (hη a).some
  let F : ∀ x, RootedPaths R x × Z → PathsTo (j x) × Z := fun x p =>
    (pathsShift (p.1.1.2.map j) ((η p.1.1.1).symm p.2).1.out, ((η p.1.1.1).symm p.2).2)
  have hinj : ∀ x, Function.Injective (F x) := by
    rintro x ⟨⟨⟨a, q⟩, ha⟩, z⟩ ⟨⟨⟨a', q'⟩, ha'⟩, z'⟩ e
    obtain rfl : a = a' := by
      induction q using Path.Homotopic.Quotient.ind with | mk γ =>
      induction q' using Path.Homotopic.Quotient.ind with | mk δ =>
      exact (hR x).unique ⟨ha, ⟨γ⟩⟩ ⟨ha', ⟨δ⟩⟩
    obtain ⟨e1, e2⟩ : pathsShift (q.map j) ((η a).symm z).1.out =
        pathsShift (q'.map j) ((η a).symm z').1.out ∧ ((η a).symm z).2 = ((η a).symm z').2 :=
      Prod.ext_iff.1 e
    have e3 : pathsShift ((q.trans q'.symm).map j) ((η a).symm z).1.out =
        ((η a).symm z').1.out := by
      rw [hmap, pathsShift_trans, e1, ← pathsShift_trans, ← hmap, trans_symm, hmap₀,
        pathsShift_refl]
    have e4 : ((η a).symm z).1 = ((η a).symm z').1 := by
      rw [← Quotient.out_eq ((η a).symm z).1,
        ← Quotient.out_eq ((η a).symm z').1]
      exact Quotient.sound ⟨_, e3⟩
    obtain rfl : z = z' := (η a).symm.injective (Prod.ext e4 e2)
    have e5 := hj _ _ (eq_refl_of_pathsShift_eq e3)
    have : q = q' :=
      calc q = q.trans (q'.symm.trans q') := by rw [symm_trans, trans_refl]
        _ = q' := by rw [← trans_assoc, e5, refl_trans]
    subst this
    rfl
  have hsurj : ∀ x, Function.Surjective (F x) := by
    rintro x ⟨w, z⟩
    obtain ⟨a, ⟨ha, ⟨γ⟩⟩, -⟩ := hR x
    let ω : Quotient (s a) := ⟦pathsShift ((mk γ).symm.map j) w⟧
    obtain ⟨h, hh⟩ : ∃ h : Path.Homotopic.Quotient a a,
        pathsShift (h.map j) ω.out = pathsShift ((mk γ).symm.map j) w :=
      Quotient.exact (s := s a) (ω.out_eq)
    refine ⟨(⟨⟨a, h.trans (mk γ)⟩, ha⟩, η a (ω, z)), Prod.ext ?_ ?_⟩
    · simp only [F, Equiv.symm_apply_apply]
      rw [hmap, pathsShift_trans, hh, ← pathsShift_trans, ← hmap, symm_trans, hmap₀,
        pathsShift_refl]
    · simp [F]
  refine ⟨fun x => Equiv.ofBijective (F x) ⟨hinj x, hsurj x⟩, fun x y q p => ?_⟩
  obtain ⟨⟨⟨a, r⟩, ha⟩, z⟩ := p
  show F y _ = _
  refine Prod.ext ?_ rfl
  show pathsShift ((r.trans q).map j) _ = pathsShift (q.map j) (pathsShift (r.map j) _)
  exact (congrArg (fun u => pathsShift u _) (hmap r q)).trans (pathsShift_trans _ _ _)

/-- Given a space that reads at each point of a subset as the classes of rooted paths, it reads at
all points of the larger space as the classes of paths, compatibly. -/
theorem exists_pathPerm_extension {j : C(U, V)} (hj : Function.Injective j)
    (hj₁ : ∀ (a : U) (q : Path.Homotopic.Quotient a a), q.map j = .refl (j a) → q = .refl a)
    (hR : ∀ x, ∃! a, a ∈ R ∧ Joined a x)
    (hZ : ∀ v : V, Cardinal.mk (PathsTo v) ≤ Cardinal.mk Z)
    (k : ∀ x : U, RootedPaths R x × Z ≃ Z) :
    ∃ d : ∀ v : V, PathsTo v × Z ≃ Z, ∀ (x y : U) (q : Path.Homotopic.Quotient x y),
      pathPerm d (q.map j) =
        .op ((k x).symm.trans (((rootedShift q).prodCongr (Equiv.refl Z)).trans (k y))) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_rootedEquiv j hj₁ hR hZ
  have he : ∀ v : V, Nonempty (PathsTo v × Z ≃ Z) := fun v =>
    have : Nonempty (PathsTo v) := ⟨⟨v, .refl v⟩⟩
    nonempty_prod_equiv (hZ v)
  let d : ∀ v : V, PathsTo v × Z ≃ Z := fun v =>
    if h : ∃ x, j x = v then h.choose_spec ▸ (Φ h.choose).symm.trans (k h.choose)
    else (he v).some
  have hd : ∀ x, d (j x) = (Φ x).symm.trans (k x) := fun x => by
    have h : ∃ x', j x' = j x := ⟨x, rfl⟩
    have key : ∀ (x') (e : j x' = j x),
        (e ▸ (Φ x').symm.trans (k x') : PathsTo (j x) × Z ≃ Z) = (Φ x).symm.trans (k x) := by
      intro x' e
      obtain rfl := hj e
      rfl
    simp only [d, dif_pos h]
    exact key _ h.choose_spec
  refine ⟨d, fun x y q => congrArg MulOpposite.op (Equiv.ext fun z => ?_)⟩
  simp only [hd, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.coe_refl, id_eq]
  rw [← hΦ x y q ((k x).symm z), Equiv.symm_apply_apply]

end Faithful

/-- If two open sets cover a space with small simply connected neighbourhoods and their
intersection is injective on fundamental groups into both, then so is each into the space. -/
theorem fundamentalGroup_map_injective_of_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : A ∪ B = univ)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hIA : ∀ e : (A ∩ B : Set X), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C((A ∩ B : Set X), A)) e))
    (hIB : ∀ e : (A ∩ B : Set X), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ : C((A ∩ B : Set X), B)) e))
    (a : A) :
    Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a) := by
  let U := (A ∩ B : Set X)
  let R : Set U := range (Quotient.out (s := pathSetoid U))
  have hR : ∀ x : U, ∃! r, r ∈ R ∧ Joined r x := fun x => by
    refine ⟨(⟦x⟧ : ZerothHomotopy U).out, ⟨mem_range_self _,
      Quotient.exact (s := pathSetoid U) (Quotient.out_eq (s := pathSetoid U) _)⟩, ?_⟩
    rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact congrArg Quotient.out ((Quotient.out_eq (s := pathSetoid U) c).symm.trans
      (Quotient.sound (s := pathSetoid U) hc))
  let Z : Type u := (Σ v : A, PathsTo v) ⊕ (Σ v : B, PathsTo v) ⊕
    (Σ x : U, PathsTo x) ⊕ ℕ
  have hk : ∀ x : U, Nonempty (RootedPaths R x × Z ≃ Z) := fun x => by
    obtain ⟨r, ⟨hr, ⟨γ⟩⟩, -⟩ := hR x
    have : Nonempty (RootedPaths R x) := ⟨⟨⟨r, mk γ⟩, hr⟩⟩
    exact nonempty_prod_equiv (Cardinal.mk_le_of_injective
      (f := fun p : RootedPaths R x => (.inr (.inr (.inl ⟨x, p.1⟩)) : Z))
      fun p p' h => Subtype.ext
        (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2))
  let k := fun x => (hk x).some
  obtain ⟨dA, hdA⟩ := exists_pathPerm_extension (U := U) (V := A) (Z := Z) (R := R)
    (j := ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩)
    (Set.inclusion_injective inter_subset_left)
    (fun e => (fundamentalGroup_map_injective_iff _ e).1 (hIA e)) hR
    (fun v => Cardinal.mk_le_of_injective (f := fun p => (.inl ⟨v, p⟩ : Z))
      fun p p' h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2) k
  obtain ⟨dB, hdB⟩ := exists_pathPerm_extension (U := U) (V := B) (Z := Z) (R := R)
    (j := ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩)
    (Set.inclusion_injective inter_subset_right)
    (fun e => (fundamentalGroup_map_injective_iff _ e).1 (hIB e)) hR
    (fun v => Cardinal.mk_le_of_injective (f := fun p => (.inr (.inl ⟨v, p⟩) : Z))
      fun p p' h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2) k
  let W : Bool → Set X := fun b => bif b then A else B
  let θ : ∀ b ⦃x y : W b⦄, Path.Homotopic.Quotient x y → (Equiv.Perm Z)ᵐᵒᵖ
    | true => fun _ _ q => pathPerm (V := A) dA q
    | false => fun _ _ q => pathPerm (V := B) dB q
  have hmix : ∀ (x y : A) (x' y' : B) (γ : Path x y) (δ : Path x' y'),
      (∀ t, (γ t : X) = δ t) → pathPerm dA (mk γ) = pathPerm dB (mk δ) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ γ δ e
    obtain rfl : x = x' := by simpa using e 0
    obtain rfl : y = y' := by simpa using e 1
    let η : Path (⟨x, hx, hx'⟩ : U) ⟨y, hy, hy'⟩ :=
      pathInSet (γ.map continuous_subtype_val) fun t => ⟨(γ t).2, by
        show (γ t : X) ∈ B
        rw [e t]
        exact (δ t).2⟩
    have e1 := hdA _ _ (mk η)
    have e2 := hdB _ _ (mk η)
    rw [← mk_map] at e1 e2
    exact ((congrArg (fun p => pathPerm dA (mk p)) (Path.ext rfl)).trans e1).trans
      (e2.symm.trans (congrArg (fun p => pathPerm dB (mk p))
        (Path.ext (funext fun t => Subtype.ext (e t)))))
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  refine eq_refl_of_pathPerm_eq_one dA ?_
  refine eq_one_of_transports (A := W) (fun b => by cases b <;> assumption)
    (fun x => ?_) hnice θ (fun b => ?_) (fun b c => ?_) (k := true) γ
    (Path.Homotopic.Quotient.exact hq)
  · rcases (hAB.symm ▸ mem_univ x : x ∈ A ∪ B) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · cases b <;> exact fun x y z q r => pathPerm_trans _ q r
  · cases b <;> cases c <;> intro x y x' y' γ δ e
    · obtain rfl : x = x' := Subtype.ext (by simpa using e 0)
      obtain rfl : y = y' := Subtype.ext (by simpa using e 1)
      rw [Path.ext (funext fun t => Subtype.ext (e t))]
    · exact (hmix x' y' x y δ γ fun t => (e t).symm).symm
    · exact hmix x y x' y' γ δ e
    · obtain rfl : x = x' := Subtype.ext (by simpa using e 0)
      obtain rfl : y = y' := Subtype.ext (by simpa using e 1)
      rw [Path.ext (funext fun t => Subtype.ext (e t))]

/-- If two path connected open sets cover a space with small simply connected neighbourhoods and
their path connected intersection has the fundamental group of the second, then the first maps
injectively on fundamental groups into the space. -/
theorem fundamentalGroup_map_injective_of_bijective_inter {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ)
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hAc : IsPathConnected A) (hBc : IsPathConnected B) (hI : IsPathConnected (A ∩ B))
    {c : (A ∩ B : Set X)} (hbij : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ : C((A ∩ B : Set X), B)) c))
    (a : A) :
    Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a) := by
  classical
  have := isPathConnected_iff_pathConnectedSpace.1 hAc
  have := isPathConnected_iff_pathConnectedSpace.1 hBc
  have := isPathConnected_iff_pathConnectedSpace.1 hI
  let U := (A ∩ B : Set X)
  let iA : C(U, A) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iB : C(U, B) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  have hsec : ∀ r : Path.Homotopic.Quotient (iB c) (iB c),
      ∃ w : Path.Homotopic.Quotient c c, w.map iB = r := fun r => hbij.2 r
  have hinj : Function.Injective fun w : Path.Homotopic.Quotient c c => w.map iB := hbij.1
  choose sec hsec using hsec
  -- paths from the base point, equal on the intersection
  let ρU := fun x : U => mk (PathConnectedSpace.somePath c x)
  have hρ : ∀ x : A, ∃ ρ : Path.Homotopic.Quotient (iA c) x,
      ∀ h : (x : X) ∈ B, ρ = ((ρU ⟨x, x.2, h⟩).map iA).cast rfl rfl := fun x => by
    by_cases h : (x : X) ∈ B
    · exact ⟨((ρU ⟨x, x.2, h⟩).map iA).cast rfl rfl, fun _ => rfl⟩
    · exact ⟨mk (PathConnectedSpace.somePath _ _), fun h' => absurd h' h⟩
  have hτ : ∀ x : B, ∃ τ : Path.Homotopic.Quotient (iB c) x,
      ∀ h : (x : X) ∈ A, τ = ((ρU ⟨x, h, x.2⟩).map iB).cast rfl rfl := fun x => by
    by_cases h : (x : X) ∈ A
    · exact ⟨((ρU ⟨x, h, x.2⟩).map iB).cast rfl rfl, fun _ => rfl⟩
    · exact ⟨mk (PathConnectedSpace.somePath _ _), fun h' => absurd h' h⟩
  choose ρ hρ using hρ
  choose τ hτ using hτ
  let G := (FundamentalGroup A (iA c))ᵐᵒᵖ
  let W : Bool → Set X := fun b => bif b then A else B
  let θ : ∀ b ⦃x y : W b⦄, Path.Homotopic.Quotient x y → G
    | true => fun x y q => .op (.fromPath ((ρ x).trans (q.trans (ρ y).symm)))
    | false => fun x y q => .op (.fromPath ((sec ((τ x).trans (q.trans (τ y).symm))).map iA))
  have hmt : ∀ {V : Type u} [TopologicalSpace V] (f : C(U, V)) {x y z : U}
      (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z),
      (q.trans r).map f = (q.map f).trans (r.map f) := by
    intro V _ f x y z q r
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    induction r using Path.Homotopic.Quotient.ind with | mk r =>
    simp only [← mk_trans, ← mk_map, Path.map_trans]
  have hms : ∀ {V : Type u} [TopologicalSpace V] (f : C(U, V)) {x y : U}
      (q : Path.Homotopic.Quotient x y), q.symm.map f = (q.map f).symm := by
    intro V _ f x y q
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    rfl
  have hsec_trans : ∀ r r', sec (r.trans r') = (sec r).trans (sec r') := fun r r' => hinj (by
    simp only [hmt, hsec])
  have hcancel : ∀ {V : Type u} [TopologicalSpace V] {o x y z : V}
      (s : ∀ v, Path.Homotopic.Quotient o v) (q : Path.Homotopic.Quotient x y)
      (r : Path.Homotopic.Quotient y z),
      (s x).trans ((q.trans r).trans (s z).symm) =
        ((s x).trans (q.trans (s y).symm)).trans ((s y).trans (r.trans (s z).symm)) := by
    intro V _ o x y z s q r
    simp only [trans_assoc]
    rw [← trans_assoc (s y).symm, symm_trans, refl_trans]
  have hmix : ∀ (x y : A) (x' y' : B) (γ : Path x y) (δ : Path x' y'),
      (∀ t, (γ t : X) = δ t) → θ true (mk γ) = θ false (mk δ) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ γ δ e
    obtain rfl : x = x' := by simpa using e 0
    obtain rfl : y = y' := by simpa using e 1
    let η : Path (⟨x, hx, hx'⟩ : U) ⟨y, hy, hy'⟩ :=
      pathInSet (γ.map continuous_subtype_val) fun t => ⟨(γ t).2, by
        show (γ t : X) ∈ B
        rw [e t]
        exact (δ t).2⟩
    have e1 : mk γ = (mk η).map iA := congrArg mk (Path.ext rfl)
    have e2 : mk δ = (mk η).map iB :=
      congrArg mk (Path.ext (funext fun t => Subtype.ext (e t).symm))
    refine congrArg MulOpposite.op ?_
    show (ρ _).trans ((mk γ).trans (ρ _).symm) =
      (sec ((τ _).trans ((mk δ).trans (τ _).symm))).map iA
    rw [hρ _ hx', hρ _ hy', hτ _ hx, hτ _ hy, e1, e2]
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [← hms iA, ← hmt iA, ← hmt iA, ← hms iB, ← hmt iB, ← hmt iB]
    exact congrArg (fun w => Path.Homotopic.Quotient.map w iA) (hinj (hsec _).symm)
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  have key := eq_one_of_transports (A := W) (fun b => by cases b <;> assumption)
    (fun x => (hAB.symm ▸ mem_univ x : x ∈ A ∪ B).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    hnice θ (fun b => ?_) (fun b b' => ?_) (k := true) γ (Path.Homotopic.Quotient.exact hq)
  · have h : (ρ a).trans ((mk γ).trans (ρ a).symm) = .refl _ := MulOpposite.op_injective key
    calc mk γ = ((ρ a).symm.trans ((ρ a).trans ((mk γ).trans (ρ a).symm))).trans (ρ a) := by
          rw [← trans_assoc (ρ a).symm, symm_trans, refl_trans, trans_assoc, symm_trans,
            trans_refl]
      _ = .refl a := by rw [h, trans_refl, symm_trans]
  · cases b
    · intro x y z q r
      refine (congrArg (fun w => MulOpposite.op (FundamentalGroup.fromPath (w.map iA)))
        ((congrArg sec (hcancel τ q r)).trans (hsec_trans _ _))).trans ?_
      simp only [hmt]
      rfl
    · exact fun x y z q r => congrArg (fun w => MulOpposite.op (FundamentalGroup.fromPath w))
        (hcancel ρ q r)
  · cases b <;> cases b' <;> intro x y x' y' γ δ e
    · obtain rfl : x = x' := Subtype.ext (by simpa using e 0)
      obtain rfl : y = y' := Subtype.ext (by simpa using e 1)
      rw [Path.ext (funext fun t => Subtype.ext (e t))]
    · exact (hmix x' y' x y δ γ fun t => (e t).symm).symm
    · exact hmix x y x' y' γ δ e
    · obtain rfl : x = x' := Subtype.ext (by simpa using e 0)
      obtain rfl : y = y' := Subtype.ext (by simpa using e 1)
      rw [Path.ext (funext fun t => Subtype.ext (e t))]

section Subsets

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]

/-- The map of a composite on fundamental groups is the composite of the maps. -/
theorem fundamentalGroup_map_comp_apply (g : C(Y, W)) (f : C(X, Y)) (x : X)
    (p : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x p =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x p) := by
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  rfl

/-- Homeomorphisms are bijective on fundamental groups. -/
theorem fundamentalGroup_map_bijective_of_homeomorph (φ : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (φ : C(X, Y)) x) := by
  refine ⟨fundamentalGroup_map_injective_of_comp (g := (φ.symm : C(Y, X))) ?_, fun q => ?_⟩
  · rw [show ((φ.symm : C(Y, X)).comp (φ : C(X, Y))) = ContinuousMap.id X from
      ContinuousMap.ext φ.symm_apply_apply]
    exact fundamentalGroup_map_id_injective x
  · induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨mk ((γ.map φ.symm.continuous).cast (φ.symm_apply_apply x).symm
      (φ.symm_apply_apply x).symm), congrArg mk (Path.ext (funext fun t => φ.apply_symm_apply _))⟩

variable {A B V : Set X}

/-- A set inside another, as a set of points of it, is homeomorphic to itself. -/
def preimageValHomeomorph (h : A ⊆ V) : A ≃ₜ (Subtype.val ⁻¹' A : Set V) where
  toFun x := ⟨⟨x, h x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [TopologicalSpace Y] [TopologicalSpace W] in
/-- Small simply connected neighbourhoods pass to open subsets. -/
theorem exists_simplyConnected_subtype (hV : IsOpen V)
    (hnice : ∀ x ∈ V, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    ∀ x : V, ∀ O ∈ 𝓝 x,
      ∃ N : Set V, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  intro x O hO
  rw [nhds_subtype, mem_comap] at hO
  obtain ⟨O', hO', hsub⟩ := hO
  obtain ⟨N, hN, hxN, hNO, hs⟩ := hnice x x.2 _ (inter_mem hO' (hV.mem_nhds x.2))
  exact ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, hxN, fun z hz => hsub (hNO hz).1,
    (preimageValHomeomorph fun z hz => (hNO hz).2).symm.toHomotopyEquiv.simplyConnectedSpace⟩

/-- `fundamentalGroup_map_injective_of_union` for two open subsets of a space and their union. -/
theorem fundamentalGroup_map_injective_of_union_subset (hA : IsOpen A) (hB : IsOpen B)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hAB : V ⊆ A ∪ B)
    (hnice : ∀ x ∈ V, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hIA : ∀ e : (A ∩ B : Set X), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C((A ∩ B : Set X), A)) e))
    (hIB : ∀ e : (A ∩ B : Set X), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ : C((A ∩ B : Set X), B)) e))
    (a : A) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hAV, continuous_inclusion _⟩ : C(A, V)) a) := by
  have hV : IsOpen V := by
    rw [hAB.antisymm (union_subset hAV hBV)]
    exact hA.union hB
  let φ := preimageValHomeomorph (inter_subset_left.trans hAV : A ∩ B ⊆ V)
  have hval : ∀ e, Function.Injective (FundamentalGroup.map
      (φ.symm : C((Subtype.val ⁻¹' (A ∩ B) : Set V), (A ∩ B : Set X))) e) := fun e =>
    (fundamentalGroup_map_bijective_of_homeomorph φ.symm e).1
  have hI : ∀ {C : Set X} (hIC : A ∩ B ⊆ C) (hC : C ⊆ V),
      (∀ e, Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion hIC, continuous_inclusion _⟩ : C((A ∩ B : Set X), C)) e)) → ∀ e,
      Function.Injective (FundamentalGroup.map
        (⟨Set.inclusion (preimage_mono hIC), continuous_inclusion _⟩ :
          C((Subtype.val ⁻¹' (A ∩ B) : Set V), (Subtype.val ⁻¹' C : Set V))) e) := by
    intro C hIC hC h e
    refine fundamentalGroup_map_injective_of_comp
      (g := ((preimageValHomeomorph hC).symm : C((Subtype.val ⁻¹' C : Set V), C)))
      fun p q hpq => hval e (h (φ.symm e) ?_)
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact hpq
  have key := fundamentalGroup_map_injective_of_union (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x : V => hAB x.2)
    (exists_simplyConnected_subtype hV hnice) (hI inter_subset_left hAV hIA)
    (hI inter_subset_right hBV hIB) (preimageValHomeomorph hAV a)
  refine fun p q hpq => (fundamentalGroup_map_bijective_of_homeomorph
    (preimageValHomeomorph hAV) a).1 (key ?_)
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  exact hpq

/-- `fundamentalGroup_map_injective_of_bijective_inter` for two open subsets of a space and their
union. -/
theorem fundamentalGroup_map_injective_of_bijective_inter_subset (hA : IsOpen A) (hB : IsOpen B)
    (hAV : A ⊆ V) (hBV : B ⊆ V) (hAB : V ⊆ A ∪ B)
    (hnice : ∀ x ∈ V, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hAc : IsPathConnected A) (hBc : IsPathConnected B) (hI : IsPathConnected (A ∩ B))
    {c : (A ∩ B : Set X)} (hbij : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ : C((A ∩ B : Set X), B)) c))
    (a : A) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hAV, continuous_inclusion _⟩ : C(A, V)) a) := by
  have hV : IsOpen V := by
    rw [hAB.antisymm (union_subset hAV hBV)]
    exact hA.union hB
  let φ := preimageValHomeomorph (inter_subset_left.trans hAV : A ∩ B ⊆ V)
  have hpc : ∀ {C : Set X}, C ⊆ V → IsPathConnected C →
      IsPathConnected (Subtype.val ⁻¹' C : Set V) := fun hC h => by
    rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 hC]
    exact h
  have hbij' : Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion (preimage_mono inter_subset_right), continuous_inclusion _⟩ :
        C((Subtype.val ⁻¹' (A ∩ B) : Set V), (Subtype.val ⁻¹' B : Set V))) (φ c)) := by
    have h := ((fundamentalGroup_map_bijective_of_homeomorph (preimageValHomeomorph hBV) _).comp
      hbij).comp (fundamentalGroup_map_bijective_of_homeomorph φ.symm (φ c))
    refine (congrArg Function.Bijective (funext fun p => ?_)).mp h
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    rfl
  have key := fundamentalGroup_map_injective_of_bijective_inter (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x : V => hAB x.2)
    (exists_simplyConnected_subtype hV hnice) (hpc hAV hAc) (hpc hBV hBc)
    (hpc (inter_subset_left.trans hAV) hI) hbij' (preimageValHomeomorph hAV a)
  refine fun p q hpq => (fundamentalGroup_map_bijective_of_homeomorph
    (preimageValHomeomorph hAV) a).1 (key ?_)
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  exact hpq

end Subsets

end Canon
