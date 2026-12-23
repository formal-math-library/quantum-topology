import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Published2.EmbeddingSpace.Sanity
import Canon.Published2.SurfaceEmbeddings

/-!
# Tests of the spaces of embeddings of surfaces
-/

namespace Published2.SurfaceEmbeddings.Sanity

universe u v

open CategoryTheory FactorizationHomology InfinityCat.OperadicNerve Topology

variable {s : Bool} {K : Type v} {N M M' : Surface.{u} s}

/-- The composite with an embedding of the target is taken in each copy. -/
theorem pushforward_apply (g : M ⟶ M') (f : SurfaceEmbeddings K N M) (k : K) :
    pushforward g f k = f k ≫ g :=
  rfl

/-- Two half-planes as an embedding of two disjoint planes in the plane. -/
theorem exists_halfPlanes : ∃ f : SurfaceEmbeddings Bool (Surface.plane.{u} false)
    (Surface.plane.{u} false), f true = Surface.planeProd .exp .id ∧
      f false = Surface.planeProd .negExp .id := by
  have h := Surface.disjoint_range_planeProd_of_fst.{u} (a := .exp) (b := .id) (a' := .negExp)
    (b' := .id) fun x y => (IncreasingMap.negExp_neg y |>.trans (IncreasingMap.exp_pos x)).ne'
  refine ⟨⟨fun k => if k then Surface.planeProd .exp .id else Surface.planeProd .negExp .id, ?_⟩,
    rfl, rfl⟩
  rintro (_ | _) (_ | _) hkl
  · exact absurd rfl hkl
  · exact h.symm
  · exact h
  · exact absurd rfl hkl

/-- A family of oriented embeddings is continuous exactly when each of its members is continuous in
the parameter and the point together. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {N M : Surface.{u} false}
    (F : T → SurfaceEmbeddings K N M) :
    Continuous F ↔ ∀ k, Continuous fun p : T × N =>
      Surface.Hom.toContinuousMap (F p.1 k) p.2 := by
  refine ⟨fun h k => ?_, fun h => Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  · exact continuous_eval.comp ((continuous_subtype_val.comp
      ((continuous_apply k).comp (continuous_subtype_val.comp (h.comp continuous_fst)))).prodMk
        continuous_snd)
  · exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ (h k)) _

/-- The embeddings of `r` disjoint copies of `N` in `M` are the morphisms of finite families of
surfaces from the family of `r` copies of `N` to the family with the one member `M` that discard no
copy. -/
theorem existsUnique_ofCopies {r : ℕ}
    (F : Fam.copies (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) r N ⟶ Fam.copies _ _ 1 M)
    (hF : ∀ i, Fam.Hom.index F i = some 0) :
    ∃! f : SurfaceEmbeddings (Fin r) N M, ∀ i, F.1 i = Sum.inr ⟨0, f i⟩ := by
  have h : ∀ i, ∃ g : N ⟶ M, F.1 i = Sum.inr ⟨0, g⟩ := by
    intro i
    have hi := hF i
    unfold Fam.Hom.index at hi
    rcases hc : F.1 i with c | ⟨j, g⟩
    · rw [hc] at hi
      exact absurd hi (by simp)
    · obtain rfl := Subsingleton.elim j 0
      exact ⟨g, rfl⟩
  choose g hg using h
  refine ⟨⟨g, fun i j hij => F.2.2 i j 0 (g i) (g j) hij (hg i) (hg j)⟩, hg, fun f hf => ?_⟩
  refine Subtype.ext (funext fun i => ?_)
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hf i).symm.trans (hg i)))).2

/-- Embeddings of disjoint copies of an oriented surface without boundary preserve orientation also
in the topological sense. -/
theorem isOrientedEmbedding [TopologicalSpace K] [DiscreteTopology K] {N M : Surface.{0} false}
    [BoundarylessManifold N.corners N] (f : SurfaceEmbeddings K N M) :
    IsOrientedEmbedding N.orientation M.orientation
      fun p : K × N => Surface.Hom.toContinuousMap (f p.1) p.2 := by
  have h := fun k => EmbeddingSpace.Sanity.isOrientedEmbedding_surface (f k)
  have h' := fun k => (h k).1.comp (Homeomorph.punitProd N).symm.isOpenEmbedding
  refine ⟨.of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun k => (h' k).continuous) ?_
    (isOpenMap_prod_of_discrete_left.2 fun k => (h' k).isOpenMap), fun k => (h k).2 ()⟩
  rintro ⟨k, x⟩ ⟨l, y⟩ hxy
  obtain rfl : k = l := by
    by_contra hkl
    exact Set.disjoint_left.1 (f.2 hkl) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  exact Prod.ext rfl ((h' k).injective hxy)

/-- The two planes of an embedding of two disjoint planes are embedded differently. -/
theorem apply_true_ne_apply_false
    (f : SurfaceEmbeddings Bool (Surface.plane.{0} false) (Surface.plane.{0} false)) :
    f true ≠ f false := fun h => by
  have hd : Disjoint (Set.range (Surface.Hom.toContinuousMap (f true)))
      (Set.range (Surface.Hom.toContinuousMap (f false))) := f.2 (by simp)
  rw [h, disjoint_self] at hd
  exact (Set.range_nonempty (h := ⟨ModelDisk.ofPlane 0⟩) _).ne_empty hd

/-- Distinct embeddings of the plane in itself have disjoint neighbourhoods. -/
theorem t2Space_plane :
    T2Space (SurfaceEmbeddings Unit (Surface.plane.{0} false) (Surface.plane.{0} false)) := by
  have : T2Space (Surface.plane.{0} false ⟶ Surface.plane.{0} false) :=
    inferInstanceAs (T2Space {_e : C(Surface.plane.{0} false, Surface.plane.{0} false) // _})
  exact inferInstanceAs
    (T2Space {_f : Unit → (Surface.plane.{0} false ⟶ Surface.plane.{0} false) // _})

/-- The composite with the identity of the plane is the embedding itself. -/
theorem pushforward_id_plane
    (f : SurfaceEmbeddings Unit (Surface.plane.{0} false) (Surface.plane.{0} false)) :
    pushforward (𝟙 _) f = f :=
  rfl

end Published2.SurfaceEmbeddings.Sanity
