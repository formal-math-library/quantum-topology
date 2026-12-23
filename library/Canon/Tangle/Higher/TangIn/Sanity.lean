import Canon.Tangle.Higher.TangIn
import Canon.Lemmas.Tangle.Higher.TangInPoints
import Canon.Lemmas.Tangle.Higher.TangInEuclidean
import Canon.Lemmas.Tangle.Higher.FramedCup
import Canon.Lemmas.Tangle.Higher.SphereFraming
import Canon.Lemmas.Tangle.Higher.CircleObstruction
import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Tangle.Higher.Globular
import Canon.Lemmas.Tangle.Higher.StrictSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Tests for the higher category of framed tangles in a framed manifold

The levels are the families of tangles; a map in the parameter pulls back and a map in the box
directions cuts.  For `ℝ^r` framed by itself the space is `Tang r 0 k`.  A straight tangle has
itself as source, target and composite; a cup goes from the empty tangle to one that is not empty.
With no box direction the vertices are the finite subsets of the manifold, so that the space
depends on it.  The framings matter: a closed curve whose Gauss map has degree two, such as the
round circle, occurs in no family of tangles in the framed line times a box.
-/

namespace HigherTangle

namespace TangIn

namespace Sanity

open CategoryTheory Opposite Simplicial

open scoped Manifold ContDiff

open HigherBord

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]
  {τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))} {k : ℕ}

/-! ### Levels and structure maps -/

/-- The `l`-simplices of the level `K` are the families over the extended `l`-simplex of tangles
with as many intervals in each direction as `K` has vertices. -/
theorem obj_obj (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))) (k : ℕ)
    (K : Fin (0 + k) → SimplexCategory) (l : ℕ) :
    ((TangIn τ k).obj (op K)).obj (op ⦋l⦌) = TangInSimplex τ k (fun i => (K i).len) l :=
  rfl

/-- A map in the parameter keeps the points: the member over `s` becomes the member over the
image of `s`. -/
theorem member_map_spatial (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : ((TangIn τ k).obj K).obj L) (s : ExtSimplex L'.unop.len) :
    member (((TangIn τ k).obj K).map f σ).M s =
      member σ.M (ExtSimplex.map f.unop.toOrderHom s) :=
  rfl

/-- A map in the parameter keeps the framings. -/
theorem map_spatial_framing (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (σ : ((TangIn τ k).obj K).obj L) (s : ExtSimplex L'.unop.len) :
    (((TangIn τ k).obj K).map f σ).framing s =
      σ.framing (ExtSimplex.map f.unop.toOrderHom s) :=
  rfl

/-- The `i`-th vertex of a simplex is the tangle over the `i`-th vertex of the extended
simplex. -/
theorem member_map_const (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) (l : ℕ) (i : Fin (l + 1))
    (σ : ((TangIn τ k).obj K).obj (op ⦋l⦌)) (s : ExtSimplex 0) :
    member (((TangIn τ k).obj K).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op σ).M s =
      member σ.M (ExtSimplex.map (fun _ : Fin 1 => i) s) :=
  rfl

/-- A map in the box directions selects intervals and keeps the points of the tangle over the box
that they span. -/
theorem mem_map_reindex_iff {K K' : (Fin (0 + k) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (σ : ((TangIn τ k).obj K).obj L)
    (x : V × (Fin (0 + k) → ℝ) × ExtSimplex L.unop.len) :
    x ∈ (((TangIn τ k).map g).app L σ).M ↔
      x ∈ σ.M ∧ ∀ i, (σ.I i).a ((g.unop i).toOrderHom 0) x.2.2 < x.2.1 i ∧
        x.2.1 i < (σ.I i).b ((g.unop i).toOrderHom (Fin.last _)) x.2.2 :=
  Iff.rfl

/-- A map in the box directions keeps the planes of the framings. -/
theorem framing_map_reindex {K K' : (Fin (0 + k) → SimplexCategory)ᵒᵖ} (g : K ⟶ K')
    (L : SimplexCategoryᵒᵖ) (σ : ((TangIn τ k).obj K).obj L) (s : ExtSimplex L.unop.len)
    (v : V × EuclideanSpace ℝ (Fin (0 + k))) (hv : v ∈ member (((TangIn τ k).map g).app L σ).M s)
    (hv' : v ∈ member σ.M s) (t : unitInterval) :
    ((((TangIn τ k).map g).app L σ).framing s).toFun ⟨v, hv⟩ t =
      (σ.framing s).toFun ⟨v, hv'⟩ t :=
  rfl

/-! ### Examples -/

/-- Identity morphisms.  Every part of a straight tangle is the straight tangle over the same
points with the selected intervals. -/
theorem map_straight (S : Set V) (hS : S.Finite) {K K' : (Fin (0 + k) → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') (L : SimplexCategoryᵒᵖ)
    (I : ∀ i : Fin (0 + k), IntSimplex (K.unop i).len L.unop.len) :
    ((TangIn τ k).map g).app L (TangInSimplex.straight τ S hS I) =
      TangInSimplex.straight τ S hS fun i => (I i).reindex (g.unop i).toOrderHom :=
  TangInSimplex.ext_framing rfl
    (Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, boxFamily_reindex_subset I _ h.2⟩, h.2⟩⟩) fun _ _ _ _ _ => rfl

/-- On a manifold with a point every level has tangles that are not empty. -/
theorem exists_nonempty (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r))) (v : V)
    (k : ℕ) (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    ∃ σ : ((TangIn τ k).obj K).obj L, σ.M.Nonempty := by
  refine ⟨TangInSimplex.straight τ {v} (Set.finite_singleton v)
    fun i => IntSimplex.const _ _ (-1) 1 (by norm_num),
    ⟨(v, 0, ExtSimplex.vertex 0), rfl, fun i => ?_⟩⟩
  simp

/-- With no box direction the vertices are the finite subsets of the manifold. -/
theorem bijOn_vertex (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r)))
    (K : (Fin (0 + 0) → SimplexCategory)ᵒᵖ) :
    Set.BijOn (fun σ : ((TangIn τ 0).obj K).obj (op ⦋0⦌) =>
      Prod.fst '' member σ.M (ExtSimplex.vertex 0)) Set.univ {S | S.Finite} := by
  refine ⟨fun σ _ => (σ.finite_member _).image _, fun σ _ σ' _ h => ?_, fun S hS => ?_⟩
  · refine TangInSimplex.eq_of_member_eq ?_
    have hinj : Function.Injective (Prod.fst : V × EuclideanSpace ℝ (Fin (0 + 0)) → V) :=
      fun a b hab => Prod.ext hab (PiLp.ext fun i => Fin.elim0 i)
    exact hinj.image_injective h
  · refine ⟨TangInSimplex.straight τ S hS fun i => Fin.elim0 i, Set.mem_univ _, ?_⟩
    ext v
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact hq
    · exact fun hv => ⟨(v, 0), ⟨hv, fun i => Fin.elim0 i⟩, rfl⟩

/-! ### The tangles in `ℝ^r` -/

/-- The space over `ℝ^r` framed by itself is the space of framed tangles in `ℝ^r`. -/
noncomputable def euclideanIso (r k : ℕ) :
    TangIn (StableFraming.self (EuclideanSpace ℝ (Fin r))) k ≅ Tang r 0 k :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun L => TangInSimplex.euclideanEquiv.toIso) (fun {L L'} f => by
      refine ConcreteCategory.hom_ext _ _ fun σ => ?_
      exact TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl))
    fun {K K'} g => by
      ext L σ : 4
      exact TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- The isomorphism keeps intervals and points. -/
theorem mem_euclideanIso_iff (r k : ℕ) (K : (Fin (0 + k) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ)
    (σ : ((TangIn (StableFraming.self (EuclideanSpace ℝ (Fin r))) k).obj K).obj L)
    (x : Total r (0 + k) L.unop.len) :
    (((euclideanIso r k).hom.app K).app L σ).I = σ.I ∧
      (x ∈ (((euclideanIso r k).hom.app K).app L σ).M ↔ (WithLp.toLp 2 x.1, x.2) ∈ σ.M) :=
  ⟨rfl, Iff.rfl⟩

/-- The space over `ℝ^r` framed by itself is globular: once the `i`-th index is `0` the later ones
do not matter up to weak equivalence, as for the morphisms of a higher category. -/
theorem isEssentiallyConstant_freeze (r k : ℕ) (i : Fin (0 + k))
    (K : Fin (0 + k) → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i K).op ⋙
      TangIn (StableFraming.self (EuclideanSpace ℝ (Fin r))) k) :=
  HigherCat.IsEssentiallyConstant.of_iso (Functor.isoWhiskerLeft _ (euclideanIso r k).symm)
    (Tang.isEssentiallyConstant_freeze r 0 k i K)

/-- The slice of the space over `ℝ^r` in the direction `i` through a multi-index. -/
noncomputable def euclideanSlice (r k : ℕ) (i : Fin (0 + k))
    (K : Fin (0 + k) → SimplexCategory) : SimplicialObject SSet :=
  HigherCat.NUpleSimplicialSpace.slice (TangIn (StableFraming.self (EuclideanSpace ℝ (Fin r))) k) i K

/-- Composition over `ℝ^r`: in every direction two families with `p + 1` and `q + 1` intervals
that agree over the last and the first interval are the two parts of exactly one family with
`p + q + 1` intervals. -/
theorem existsUnique_slice_glue (r k : ℕ) (i : Fin (0 + k))
    (K : Fin (0 + k) → SimplexCategory) (p q : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((euclideanSlice r k i K).obj (op ⦋p⦌)).obj L)
    (σ₂ : ((euclideanSlice r k i K).obj (op ⦋q⦌)).obj L)
    (h : ((euclideanSlice r k i K).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L σ₁ =
      ((euclideanSlice r k i K).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L σ₂) :
    ∃! σ : ((euclideanSlice r k i K).obj (op ⦋p + q⦌)).obj L,
      ((euclideanSlice r k i K).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op).app L σ = σ₁ ∧
        ((euclideanSlice r k i K).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl).op).app L σ = σ₂ := by
  let e : euclideanSlice r k i K ≅ HigherCat.NUpleSimplicialSpace.slice (Tang r 0 k) i K :=
    Functor.isoWhiskerLeft _ (euclideanIso r k)
  let φ := fun (n : SimplexCategoryᵒᵖ) => ((e.app n).app L).toEquiv
  have hnat : ∀ {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) (x : ((euclideanSlice r k i K).obj a).obj L),
      φ b (((euclideanSlice r k i K).map g).app L x) =
        ((HigherCat.NUpleSimplicialSpace.slice (Tang r 0 k) i K).map g).app L (φ a x) :=
    fun g x => ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality g) L) x
  obtain ⟨σ, ⟨h₁, h₂⟩, hu⟩ := Tang.existsUnique_slice_glue r 0 k i K p q L (φ _ σ₁) (φ _ σ₂)
    (by rw [← hnat, ← hnat, h])
  refine ⟨(φ _).symm σ, ⟨(φ _).injective ?_, (φ _).injective ?_⟩, fun σ' hσ' => ?_⟩
  · rw [hnat, Equiv.apply_symm_apply, h₁]
  · rw [hnat, Equiv.apply_symm_apply, h₂]
  · refine (φ _).eq_symm_apply.2 (hu _ ⟨?_, ?_⟩)
    · rw [← hnat, hσ'.1]
    · rw [← hnat, hσ'.2]

/-- A morphism that is no identity: some 1-morphism of the tangles in the framed line has an
empty source and a target that is not empty. -/
theorem exists_source_empty_target_nonempty :
    ∃ σ : ((TangIn (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1).obj
        (op fun _ => ⦋1⦌)).obj (op ⦋0⦌),
      (((TangIn (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1).map
          (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
            fun _ => SimplexCategory.δ 1)).app _ σ).M = ∅ ∧
        (((TangIn (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1).map
          (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
            fun _ => SimplexCategory.δ 0)).app _ σ).M.Nonempty := by
  obtain ⟨σ, -, hs, ht⟩ := Tang.exists_cup_source_target
  refine ⟨TangInSimplex.ofEuclidean σ, Set.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
  · have hx' : ((WithLp.ofLp x.1, x.2) : Total 1 (0 + 1) 0) ∈ (((Tang 1 0 1).map
        (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 1)).app _ σ).M := hx
    rw [hs] at hx'
    exact hx'
  · obtain ⟨v, hv⟩ : ∃ v, v ∈ fibre (((Tang 1 0 1).map
        (Quiver.Hom.op (X := fun _ => ⦋0⦌) (Y := fun _ => ⦋1⦌)
          fun _ => SimplexCategory.δ 0)).app _ σ).M (ExtSimplex.vertex 0) := by
      refine ⟨WithLp.toLp 2 (Sum.elim (fun _ => Real.sqrt (3 / 16)) fun _ => 7 / 8), ?_⟩
      rw [ht]
      constructor
      · show (7 / 8 : ℝ) = 1 / 2 + 2 * Real.sqrt (3 / 16) ^ 2
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      · norm_num
    exact ⟨(WithLp.toLp 2 fun i => v (Sum.inl i), fun j => v (Sum.inr j), ExtSimplex.vertex 0), hv⟩

/-! ### The framing constraint -/

/-- The round circle is no tangle in the framed line: in no family of any level with one box
direction is a member the unit circle of `ℝ × ℝ`, as the circle is not `1`-framed in the plane.
The arcs of the cup, above, are. -/
theorem member_ne_circle (K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((TangIn (StableFraming.self (EuclideanSpace ℝ (Fin 1))) 1).obj K).obj L)
    (s : ExtSimplex L.unop.len) :
    member σ.M s ≠ euclideanPair 1 (0 + 1) ⁻¹' Metric.sphere 0 1 := by
  intro h
  let e : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) ≃ₗᵢ[ℝ] ℂ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv).trans
      Complex.orthonormalBasisOneI.repr.symm
  have F := (TangInSimplex.toEuclidean σ).framing s
  have hfib : fibre (TangInSimplex.toEuclidean σ).M s = e ⁻¹' Metric.sphere (0 : ℂ) 1 := by
    ext v
    change (euclideanPair 1 (0 + 1)).symm v ∈ member σ.M s ↔ _
    simp [h]
  rw [hfib] at F
  exact (isEmpty_framing_preimage_circle e _).false F

end Sanity

end TangIn

end HigherTangle
