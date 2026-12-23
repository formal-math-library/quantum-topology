import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Links2.ManifoldSpace.Cover
import Canon.Lemmas.Links2.ManifoldSpace.Gauss
import Canon.Lemmas.Links2.ManifoldSpace.Origin
import Canon.Lemmas.Links2.ManifoldSpace.Represent
import Canon.Lemmas.Links2.ManifoldSpace.Topology
import Canon.Published2.ManifoldSpace.Space

/-!
# Tests for spaces of submanifolds with a tangential structure

The continuous families are the continuous maps to a topological space. The points of the space
without structure are the library's closed submanifolds. Families can be glued over an open cover of
the parameters. Without structure the manifolds confined to `ℝ^k × (-1, 1)^(N - k)` are the closed
submanifolds in this set: all of them for `k = N`, and for `k < N` a point at distance `1` along the
axis `k` is not one of them. A point is no curve.
-/

namespace Published2.ManifoldSpace

namespace SpaceSanity

open CategoryTheory Opposite Set Filter HigherBord
open scoped Topology

section General

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] {n : ℕ∞}
  {d : ℕ} {U : Set V} {ξ : Y → Submodule ℝ V} {S : Set (Set (V × Y))}

/-- The families over a point are the submanifolds with structure. -/
theorem exists_member_eq_iff {W : Set (V × Y)} :
    (∃ F : StructuredFamily n d U ξ Unit, F.member () = W) ↔
      IsStructuredFamily n d U ξ fun _ : Unit => W :=
  ⟨fun ⟨F, h⟩ => h ▸ F.isStructuredFamily, fun h => ⟨⟨fun _ => W, h⟩, rfl⟩⟩

/-- A continuous map of parameters pulls the members back. -/
theorem member_map {P Q : TopCat.{0}} (f : Q ⟶ P) (F : StructuredFamily n d U ξ P) (q : Q) :
    StructuredFamily.member ((structuredFamilies n d U ξ).map f.op F) q = F.member (f q) :=
  rfl

/-- The base point has empty members, over all spaces of parameters. -/
theorem member_emptyFamily (P : TopCat.{0}ᵒᵖ) (p : P.unop) :
    StructuredFamily.member (emptyFamily n d U ξ P) p = ∅ :=
  rfl

/-- A family belongs to a subspace when its members do, over every point of the parameters. -/
theorem mem_subspace_iff {P : TopCat.{0}} (F : (structuredFamilies n d U ξ).obj (op P)) :
    F ∈ (subspace n d U ξ S).obj (op P) ↔ ∀ p : P, (structuredFamilies n d U ξ).map
      (TopCat.ofHom (.const PUnit p)).op F ∈ (subspace n d U ξ S).obj (op (TopCat.of PUnit)) :=
  ⟨fun h p _ => h p, fun h p => h p PUnit.unit⟩

/-- The subspace of all manifolds is the whole space, and that of no manifolds has no points. -/
theorem subspace_univ_empty : subspace n d U ξ univ = ⊤ ∧
    (subspace n d U ξ ∅).obj (op (TopCat.of PUnit)) = ∅ :=
  ⟨Subfunctor.ext (funext fun _ => Set.ext fun _ => ⟨fun _ => trivial, fun _ _ => trivial⟩),
    eq_empty_of_forall_notMem fun _ h => h PUnit.unit⟩

/-- Families of submanifolds with structure can be glued over an open cover of the parameters: they
form a sheaf. -/
theorem exists_glue {P ι : Type} [TopologicalSpace P] {O : ι → Set P} (hO : ∀ i, IsOpen (O i))
    (hc : ∀ p, ∃ i, p ∈ O i) (F : ∀ i, StructuredFamily n d U ξ (O i))
    (hF : ∀ (i j : ι) (p : P) (hi : p ∈ O i) (hj : p ∈ O j),
      (F i).member ⟨p, hi⟩ = (F j).member ⟨p, hj⟩) :
    ∃! G : StructuredFamily n d U ξ P, ∀ (i : ι) (p : O i), G.member p = (F i).member p := by
  choose i hi using hc
  have hW (j : ι) (p : O j) : (F (i p)).member ⟨p, hi p⟩ = (F j).member p := hF _ _ _ _ _
  refine ⟨⟨fun p => (F (i p)).member ⟨p, hi p⟩, isStructuredFamily_of_cover fun p =>
    ⟨O (i p), hO _, hi p, ?_⟩⟩, hW, fun G hG => ?_⟩
  · simp_rw [hW]
    exact (F (i p)).isStructuredFamily
  · ext p : 2
    exact hG (i p) ⟨p, hi p⟩

end General

/-- **The presheaf of the continuous families is a space**: a topological space, whose points are
the submanifolds with structure, represents it. So the continuous families are the continuous maps
to this space. -/
theorem isRepresentable_structuredFamilies {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace Y] {d : ℕ} {U : Set V} (hU : IsOpen U)
    (ξ : Y → Submodule ℝ V) : (structuredFamilies ⊤ d U ξ).IsRepresentable :=
  (representableBy_structuredFamilies hU).isRepresentable

section Gauss

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ∞}
  {d : ℕ} {U : Set V}

/-- The graph of the Gauss map lies over the submanifold. -/
theorem image_fst_gauss {M : Set V} (hM : IsSubmanifold d M) :
    Prod.fst '' {z : V × RealGrassmannian d V | z.1 ∈ M ∧ z.2.toSubmodule = tangentSpace M z.1} =
      M := by
  ext x
  refine ⟨fun ⟨z, hz, hx⟩ => hx ▸ hz.1, fun hx => ?_⟩
  refine ⟨(x, ⟨(tangentSpace M x).starProjection, isStarProjection_starProjection, ?_⟩),
    ⟨hx, Submodule.range_starProjection _⟩, rfl⟩
  rw [Submodule.range_starProjection]
  exact finrank_tangentSpace hM hx

/-- For the tautological planes a submanifold has one structure only, the Gauss map. -/
theorem eq_gauss {W : Set (V × RealGrassmannian d V)}
    (hW : IsStructuredFamily n d U RealGrassmannian.toSubmodule fun _ : Unit => W) :
    {z | z.1 ∈ Prod.fst '' W ∧ z.2.toSubmodule = tangentSpace (Prod.fst '' W) z.1} = W := by
  have hinj : Function.Injective (RealGrassmannian.toSubmodule (d := d) (E := V)) := fun A B h =>
    Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff A.2.1 B.2.1).2 h)
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨⟨x', y'⟩, hy', rfl⟩, hy⟩
    have h : y = y' := hinj (hy.trans (hW.tangentSpace_eq (p := ()) hy'))
    exact h ▸ hy'
  · exact fun h => ⟨⟨_, h, rfl⟩, (hW.tangentSpace_eq (p := ()) h).symm⟩

/-- The points of the space of submanifolds without structure are the library's closed
submanifolds. -/
theorem exists_equiv_closedSubmanifold (n : ℕ∞) (hn : 1 ≤ n) (d : ℕ) (U : Set V) :
    ∃ e : ClosedSubmanifold U d ≃ StructuredFamily n d U
        (RealGrassmannian.toSubmodule (d := d) (E := V)) Unit,
      ∀ M, Prod.fst '' (e M).member () = M.1 := by
  have hfam (M : ClosedSubmanifold U d) : IsContinuousFamily n d U fun _ : Unit => M.1 :=
    isContinuousFamily_const_iff.2 M.2
  exact ⟨⟨fun M => ⟨_, (hfam M).gauss hn⟩, fun F => ⟨Prod.fst '' F.member (),
      isContinuousFamily_const_iff.1 F.isStructuredFamily.isContinuousFamily⟩,
    fun M => Subtype.ext (image_fst_gauss M.2.2.2),
    fun F => StructuredFamily.ext (funext fun _ => eq_gauss F.isStructuredFamily)⟩,
    fun M => image_fst_gauss M.2.2.2⟩

end Gauss

/-- The continuous maps to the library's space of submanifolds have closed total space, as the
families here have: a manifold does not appear inside `U`. -/
theorem mem_of_mem_closure_of_continuous {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} {U : Set V} (hU : IsOpen U)
    {F : P → SubmanifoldSpace U d} (hF : Continuous F) :
    ∀ z ∈ closure {z : P × V | z.2 ∈ (F z.1).1}, z.2 ∈ U → z.2 ∈ (F z.1).1 := fun _ hz hzU =>
  ManifoldSpace.mem_of_mem_closure_of_continuous hU hF hz hzU

/-- The space with the two points `∅` and `{0}` in the space of finite subsets of the line is
discrete: a family over the line is known when its member at `0` is. -/
theorem injective_map_const : Function.Injective
    ((subspace 1 0 univ (fun _ : Unit => (⊥ : Submodule ℝ ℝ)) {∅, {(0, ())}}).toFunctor.map
      (TopCat.ofHom (ContinuousMap.const Unit (0 : ℝ))).op) := by
  have key (F : StructuredFamily 1 0 univ (fun _ : Unit => (⊥ : Submodule ℝ ℝ)) ℝ)
      (hmem : ∀ t, F.member t = ∅ ∨ F.member t = {(0, ())}) (t : ℝ) : F.member t = F.member 0 := by
    have h := F.isStructuredFamily.isContinuousFamily
    have hopen : IsOpen {t | (F.member t).Nonempty} := isOpen_iff_mem_nhds.2 fun t ⟨z, hz⟩ => by
      filter_upwards [h.eventually_inter_nonempty le_rfl ⟨z, hz, rfl⟩ univ_mem] with s hs
      exact hs.left.of_image
    have hclosed : IsClosed {t | (F.member t).Nonempty} := isOpen_compl_iff.1 <|
      isOpen_iff_mem_nhds.2 fun t ht => by
        have ht' : F.member t = ∅ := not_nonempty_iff_eq_empty.1 ht
        filter_upwards [h.eventually_inter_eq_empty isCompact_singleton (subset_univ {0})
          (show Prod.fst '' F.member t ∩ {0} = ∅ by simp [ht'])] with s hs hs'
        rcases hmem s with h0 | h0
        · simp [h0] at hs'
        · simp [h0] at hs
    have h2 (t : ℝ) : (F.member t).Nonempty ↔ (F.member 0).Nonempty := by
      rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h1 | h1
      · exact iff_of_false (fun ht => h1.le ht) fun ht => h1.le ht
      · exact iff_of_true (h1.ge (mem_univ t)) (h1.ge (mem_univ 0))
    rcases hmem t with ht | ht <;> rcases hmem 0 with h0 | h0
    · rw [ht, h0]
    · exact absurd ((h2 t).2 (by simp [h0])) (by simp [ht])
    · exact absurd ((h2 t).1 (by simp [ht])) (by simp [h0])
    · rw [ht, h0]
  intro F G hFG
  have h0 : F.1.member 0 = G.1.member 0 :=
    congrFun (congrArg (fun F => StructuredFamily.member F.1) hFG) ()
  exact Subtype.ext (StructuredFamily.ext (funext fun t =>
    (key F.1 F.2 t).trans (h0.trans (key G.1 G.2 t).symm)))

/-! ### Confined manifolds -/

/-- For `k = N` all closed submanifolds with structure are confined. -/
theorem confined_self {Y : Type*} [TopologicalSpace Y] (n : ℕ∞) (d : ℕ) {N : ℕ}
    (ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))) : confined n d N ξ = ⊤ :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ =>
    ⟨fun _ => trivial, fun _ _ _ _ i hi => absurd i.2 (not_lt.2 hi)⟩)

/-- Without structure the points of the space of confined manifolds are the closed submanifolds of
`ℝ^N` that lie in `ℝ^k × (-1, 1)^(N - k)`. -/
theorem image_confined_toSubmodule {n : ℕ∞} (hn : 1 ≤ n) (d k N : ℕ) :
    (fun W => Prod.fst '' StructuredFamily.member W PUnit.unit) '' (confined n d k
      (RealGrassmannian.toSubmodule (d := d) (E := EuclideanSpace ℝ (Fin N)))).obj
        (op (TopCat.of PUnit)) =
      {M | IsClosed M ∧ IsSubmanifold d M ∧ ∀ x ∈ M, ∀ i : Fin N, k ≤ i → |x i| < 1} := by
  ext M
  constructor
  · rintro ⟨W, hk, rfl⟩
    have h := W.isStructuredFamily.isContinuousFamily
    exact ⟨isClosed_of_closure_subset fun x hx => h.mem_of_mem_closure (PUnit.unit, x)
        (map_mem_closure (f := fun y => (PUnit.unit, y)) (by fun_prop) hx fun _ hy => hy) trivial,
      h.isSubmanifold _, fun _ ⟨z, hz, hx⟩ => hx ▸ hk PUnit.unit z hz⟩
  · rintro ⟨hc, hM, hk⟩
    have h : IsContinuousFamily n d univ fun _ : PUnit => M :=
      isContinuousFamily_const_iff.2 ⟨subset_univ _, fun x hx => hc.closure_subset hx.1, hM⟩
    exact ⟨⟨_, h.gauss hn⟩, fun _ z hz => hk _ hz.1, image_fst_gauss hM⟩

/-- A moving point is confined when its last coordinates stay in `(-1, 1)`. -/
theorem mem_confined_iff {n : ℕ∞} {N k : ℕ} {P : TopCat.{0}} {x : P → EuclideanSpace ℝ (Fin N)}
    (F : (structuredFamilies n 0 univ fun _ : Unit => ⊥).obj (op P))
    (hF : ∀ p, StructuredFamily.member F p = {(x p, ())}) :
    F ∈ (confined n 0 k fun _ : Unit => ⊥).obj (op P) ↔
      ∀ p, ∀ i : Fin N, k ≤ i → |x p i| < 1 := by
  refine forall_congr' fun p => ?_
  rw [hF p]
  exact ⟨fun h => h _ rfl, fun h _ hz => hz ▸ h⟩

/-- Not an example: a point is no curve. -/
theorem member_ne_singleton {n : ℕ∞} {Y : Type*} [TopologicalSpace Y] {N : ℕ} {P : TopCat.{0}}
    {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (F : (structuredFamilies n 1 univ ξ).obj (op P)) (p : P) (x : EuclideanSpace ℝ (Fin N))
    (y : Y) : StructuredFamily.member F p ≠ {(x, y)} := by
  intro h
  have h1 := finrank_tangentSpace (F.isStructuredFamily.isContinuousFamily.isSubmanifold p)
    (x := x) ⟨(x, y), h.ge rfl, rfl⟩
  have h0 : tangentSpace {x} x = ⊥ := by
    simpa using (isStructuredFamily_singleton.{0, 0} (P := Unit) 0 x).tangentSpace_eq (p := ()) rfl
  beta_reduce at h1
  rw [h, image_singleton, h0, finrank_bot] at h1
  exact zero_ne_one h1

end SpaceSanity

end Published2.ManifoldSpace
